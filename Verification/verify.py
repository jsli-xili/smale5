#!/usr/bin/env python3
"""Build Smale5 and check its specifications, theorem dependencies and axiom reports."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from datetime import datetime, timezone

from check_axioms import PRINT_RE, read_log, validate
from check_vendor import check_files, check_vendor, parse_graph, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = {
    "smale5.pdf": "03a75fb9b7e3ef11b0d1340c7f815903737e0c27e22fb7e59b8f1bf490624c3e",
    "smale5.tex": "075f6f2e2360b275a4fca20ee4caf7ef06cea84f2552deb5eb2ebfd3b061049f",
}
RESULTS = {
    "Smale5.isAbsIrreducible_of_nonsingular_rat_point",
    "Smale5.singResQ_ne_zero",
    "Smale5.singResZ_ne_zero",
    "Smale5.singResZ_eval_eq_zero",
    "Smale5.exists_bounded_intZero_of_singular",
    "Smale5.finite_singular_intZeros",
    "Smale5.exists_nonsingular_intZero_of_infinite",
    "Smale5.tower_coeff",
    "Smale5.Paper.lemma4_unconditional",
    "Smale5.Paper.theorem1_via_lemma4",
    "Smale5.Paper.theorem2_via_lemma4_frozen",
    "Smale5.Paper.corollary3_via_lemma4",
    "Smale5.Paper.all_via_lemma4",
    "Smale5.paper",
    "Smale5.infinite_places",
    "Smale5.Paper.line_forms",
    "Smale5.Paper.lemma4_iff_places",
    "Smale5.Paper.Places.root_iff",
    "Smale5.Paper.Places.correspondence",
    "Smale5.Paper.Places.model_exists",
    "Smale5.Paper.Places.moves_as_action",
    "Smale5.Paper.Places.preserves_infinity",
    "Smale5.Paper.Places.rational_parameter",
    "Smale5.Paper.Places.real_parameter",
    "Smale5.Paper.Places.change_model",
    "Smale5.Paper.Places.exists_embedding",
    "Smale5.Paper.Places.one_class",
    "Smale5.Paper.Places.split_class",
    "Smale5.Paper.Places.pair_class",
    "Smale5.Paper.Places.classify",
    "Smale5.Paper.Places.denominator_iff_classified",
    "Smale5.Paper.Places.two_place_cases",
    "Smale5.Paper.Places.infinite_image",
    "Smale5.Paper.Places.finite_split",
    "Smale5.Paper.Places.quadratic_divisor",
    "Smale5.Paper.Places.finite_imaginary",
    "Smale5.Paper.Places.line_case",
    "Smale5.Paper.Places.infinite_places",
    "Smale5.Paper.smaleSize_bounds",
    "Smale5.Paper.smale_length_bounds",
    "Smale5.main",
    "Smale5.smale_fifth",
    "Smale5.feasibility_np",
    "Smale5.theorem1",
    "Smale5.theorem2",
    "Smale5.corollary3",
    "Smale5.lemma4",
    "Smale5.machines",
    "Smale5.dense_length_bounds",
    "Smale5.quantitativeSiegel_proved",
    "Smale5.siegel_statement_eq",
    "EffectiveMordellSharpProofB.theoremProved",
}


def check_audit(path, required, size):
    names = PRINT_RE.findall(path.read_text(encoding="utf-8"))
    require(len(names) == len(set(names)) == size, f"Unexpected audit query count in {path}")
    require(required <= set(names), f"Missing axiom queries in {path}: {sorted(required - set(names))}")


def package_overrides(packages, file):
    """Reuse an existing set of Lake packages at the locked Git revisions."""
    data = json.loads((ROOT / "lake-manifest.json").read_bytes())
    entries = []
    for p in data["packages"]:
        source = (packages / p["name"]).resolve()
        require((source / ".git").exists(), f"Missing Git checkout {source}")
        head = sp.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
        require(head == p["rev"], f"Wrong revision for {p['name']}")
        entry = {k: p[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
        entries.append(dict(entry, type="path", dir=str(source)))
    file.write_text(json.dumps(dict(version=data["version"], packages=entries)), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true", help="Check sources and run Python tests only")
    parser.add_argument("--mathlib-cache", action="store_true", help="Retrieve the pinned Mathlib cache")
    parser.add_argument("--fresh", action="store_true", help="Rehash Lake inputs and replay Smale5 modules")
    parser.add_argument("--proof-b", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--packages", type=Path, help="Reuse an existing .lake/packages directory")
    args = parser.parse_args()
    if args.packages and args.mathlib_cache:
        parser.error("Choose either --packages or --mathlib-cache")
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "1")
    for script in ("test_audit", "check_source", "check_imports", "check_statements"):
        sp.run([sys.executable, "-B", HERE / (script + ".py")], cwd=ROOT, env=env, check=True)
    check_files(ROOT / "paper", PAPER)
    check_audit(ROOT / "CoreAudit.lean", RESULTS, 925)
    print("Bundled paper and audit queries match.", flush=True)
    sources = check_vendor()
    if args.preflight:
        print("Static checks passed. Lean has not run.")
        return

    logs = HERE / "LocalLogs" / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S-%fZ")
    logs.mkdir(parents=True)
    print(f"Logs: {logs}", flush=True)

    lake = ["lake"]
    if args.packages:
        overrides = logs / "packages.json"
        package_overrides(args.packages, overrides)
        lake.extend(["--no-cache", "--packages=" + str(overrides)])
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"

    def run(stage, *cmd):
        print(f"[{stage}] {' '.join(cmd)}", flush=True)
        log = logs / (stage + ".log")
        with log.open("wb") as stream:
            result = sp.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=sp.STDOUT)
        if result.returncode:
            print(read_log(log)[-4000:], file=sys.stderr)
            raise SystemExit(f"Failed at {stage}. See {log}")
        return read_log(log)

    def build():
        run("build", *lake, *(["--rehash"] if args.fresh else []), "build")
        require(manifest.read_bytes() == pinned, "Lake changed the dependency manifest")

    def audit(stage, path):
        report = run(stage, *lake, "env", "lean", path)
        count = validate((ROOT / path).read_text(encoding="utf-8"), report)
        print(f"{stage} passed for {count} declarations.", flush=True)

    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + version + "," in run("toolchain", "lean", "--version"), "Wrong Lean version")
    parse_graph(sources, env, logs / "headers.log")
    manifest = ROOT / "lake-manifest.json"
    pinned = manifest.read_bytes()
    if args.mathlib_cache:
        run("cache", *lake, "exe", "cache", "get")
    build()
    run("specifications", *lake, "env", "lean", "Verification/Specifications.lean")
    audit("axioms", "CoreAudit.lean")
    audit("interface", "Verification/SiegelInterface.lean")
    if args.fresh:
        result = run("kernel", *lake, "env", "leanchecker", "-v", "Smale5")
        checked = re.findall(r"^replaying (\S+)\s*$", result, re.M)
        modules = [".".join(p.relative_to(ROOT).with_suffix("").parts)
                   for p in (ROOT / "Smale5").rglob("*.lean")] + ["Smale5"]
        require(sorted(checked) == sorted(modules), "Unexpected module set in kernel replay")
        print(f"Kernel replay passed for {len(checked)} Smale5 modules.", flush=True)
    check_vendor()
    print("Smale5 verification passed.")


if __name__ == "__main__":
    main()
