"""Compare proof B against Sutherland's Project 06 source inventory."""
from pathlib import Path
from contextlib import redirect_stdout
import hashlib
import json
import sys

from check_vendor import PROJECT, VENDOR, check_vendor, require

RECORD = "https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/"
MANIFEST = RECORD + "logs/src.sha256"
# SHA-256 of the LF-terminated subset of the MIT manifest, sorted by relative path.
EXPECTED = "3c00677d5840b3ae4204b8d8e79c00a684ed7f632043c0d95845f2dc47abb0ce"


def check(manifest=None):
    with redirect_stdout(sys.stderr):
        sources = check_vendor()
    project = VENDOR / PROJECT
    paths = [Path(p).relative_to(PROJECT).as_posix() for p in sources]
    paths.extend(["lakefile.toml", "lake-manifest.json", "lean-toolchain"])
    hashes = {p: hashlib.sha256((project / p).read_bytes()).hexdigest() for p in paths}
    lines = "".join(f"{hashes[p]}  ./{p}\n" for p in sorted(hashes))
    fingerprint = hashlib.sha256(lines.encode()).hexdigest()
    require(fingerprint == EXPECTED, "The proof B files differ from the pinned MIT inventory.")
    if manifest:
        published = {}
        for line in Path(manifest).read_text(encoding="utf-8").splitlines():
            digest, path = line.split("  ./", 1)
            require(path not in published, f"Duplicate MIT inventory entry: {path}")
            published[path] = digest
        for p, digest in hashes.items():
            require(published.get(p) == digest, f"File differs from the MIT manifest: {p}")
    return {
        "upstream_record": RECORD + "index.html#EffectiveMordellSharpProvedB",
        "source_manifest": MANIFEST,
        "compared_with": "supplied manifest and pinned digest" if manifest else "pinned digest",
        "lean_files": len(sources),
        "config_files": 3,
        "subset_sha256": fingerprint,
        "upstream_declaration": "EffectiveMordellSharpProofB.theoremProved",
        "upstream_type": "EffectiveMordellSharp.AllDegrees",
        "interface": "Smale5.BridgeCheck.from_all_degrees",
        "joint_target": "Smale5.main",
    }


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "Usage: python3 Verification/check_mit.py [src.sha256]")
    print(json.dumps(check(*sys.argv[1:]), indent=2))
