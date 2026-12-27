"""Check the upstream files and reconstruct the exact proof B module graph."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VENDOR = ROOT / "Vendor" / "Alpoge"
PROJECT = Path("projects/06-vojta")
SRC = PROJECT / "src"
COMMIT = "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
TARGET = "Statements.EffectiveMordellSharpProvedB"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_files(base, expected):
    for name, digest in expected.items():
        p = base / name
        require(p.is_file(), f"Missing file {p}")
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, f"SHA-256 mismatch for {p}")


def pins(base):
    manifest = json.loads((base / "lake-manifest.json").read_bytes())
    return {p["name"]: p["rev"] for p in manifest["packages"]}


def check_vendor():
    lock = json.loads((HERE / "external.lock.json").read_bytes())
    require(lock["commit"] == COMMIT and lock["target"] == TARGET, "Unexpected proof B version")
    expected = lock["sha256"]
    files = {f.relative_to(VENDOR).as_posix() for f in VENDOR.rglob("*") if f.is_file()}
    require(files == set(expected), f"Vendor files differ from lock: {sorted(files ^ set(expected))[:4]}")
    check_files(VENDOR, expected)
    project = VENDOR / PROJECT
    require(pins(project) == pins(ROOT), "Dependency revisions differ between projects")
    require((project / "lean-toolchain").read_text().strip() == (ROOT / "lean-toolchain").read_text().strip(),
            "Lean toolchains differ between projects")
    upstream = (project / "lakefile.toml").read_text(encoding="utf-8")
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    for section in upstream.split("[[lean_lib]]")[1:]:
        if any(f'name = "{lib}"' in section for lib in ("Statements", "P", "Q")):
            section = section.strip().replace('srcDir = "src"', f'srcDir = "Vendor/Alpoge/{SRC.as_posix()}"')
            require(section in config, "Lake library layout or upstream compiler options changed")
    sources = sorted(f for f in expected if f.endswith(".lean"))
    require(len(sources) == 4263, "Unexpected number of upstream sources")
    print(f"Matched {len(sources)} Lean files and {len(files) - len(sources)} metadata files at {COMMIT}.",
          flush=True)
    return sources


def check_graph(graph, target):
    seen = set()
    todo = [target]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        require(name in graph, f"Missing upstream module {name}")
        seen.add(name)
        for dep in graph[name]:
            if dep.split(".")[0] not in {"Mathlib", "Init"}:
                todo.append(dep)
    require(seen == set(graph), f"Unreachable upstream modules: {sorted(set(graph) - seen)[:4]}")
    return sum(len(set(graph[name]) & seen) for name in seen)


def parse_graph(sources, env, log):
    names = [".".join(Path(p).relative_to(SRC).with_suffix("").parts) for p in sources]
    paths = "".join(f"Vendor/Alpoge/{p}\n" for p in sources)
    result = sp.run(["lean", "--run", "Verification/CheckImports.lean"], cwd=ROOT, env=env,
                    input=paths, capture_output=True, encoding="utf-8")
    log.write_text(result.stdout + result.stderr, encoding="utf-8")
    lines = result.stdout.splitlines()
    require(result.returncode == 0 and len(lines) == len(names), f"Lean header parsing failed. See {log}")
    graph = {name: line.split() for name, line in zip(names, lines)}
    edges = check_graph(graph, TARGET)
    require(edges == 9869, f"Unexpected number of proof B imports: {edges}")
    print(f"Lean header check passed for {len(graph)} upstream modules and {edges} internal imports.", flush=True)


if __name__ == "__main__":
    import os
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as work:
        parse_graph(check_vendor(), os.environ.copy(), Path(work) / "headers.log")
