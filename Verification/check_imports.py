#!/usr/bin/env python3
"""Check import closure and verify that non-Siegel modules do not import SiegelBridge."""

from __future__ import annotations

import re
from functools import lru_cache
import sys
from pathlib import Path

from check_source import strip_comments

IMPORT_RE = re.compile(
    r"^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)",
    re.MULTILINE,
)

# These modules and those matching the prefixes below must be independent of the Siegel bound.
SIEGEL_FREE_EXPLICIT = {
    "Smale5.Definitions",
    "Smale5.Rational.Complete",
    "Smale5.Paper.Places",
    "Smale5.Paper.Classification",
    "Smale5.Paper.IntegralPlaces",
    "Smale5.Local.BranchBounds",
    "Smale5.DenseEncoding",
    "Smale5.Arithmetic.BezoutDivisibility",
    "Smale5.Complexity.Theorems1And2",
    "Smale5.Complexity.Theorem2FromClause3",
}
SIEGEL_FREE_PREFIXES = (
    "Series", "Branch", "Clause3", "Local", "Hensel", "Formal", "Gauss",
    "UnitDiscriminant", "PowerSeries", "Tschirnhaus", "GeneralRoot",
    "EffectiveEisenstein", "Prefix", "FunctionField", "RiemannRoch",
)


def discover_siegel_free_modules(root: Path) -> set[str]:
    modules = set(SIEGEL_FREE_EXPLICIT)
    for path in (root / "Smale5").rglob("*.lean"):
        stem = path.stem
        if stem.startswith(SIEGEL_FREE_PREFIXES) or path.is_relative_to(root / "Smale5" / "Series"):
            rel = path.relative_to(root / "Smale5").with_suffix("")
            modules.add("Smale5." + ".".join(rel.parts))
    return modules


def module_to_path(root: Path, mod: str) -> Path:
    return root / (mod.replace(".", "/") + ".lean")


@lru_cache(maxsize=None)
def imports(path: Path) -> tuple[str, ...]:
    return tuple(IMPORT_RE.findall(strip_comments(path.read_text(encoding="utf-8"))))


def collect_local_imports(root: Path, mod: str, visited: set[str] | None = None) -> set[str]:
    if visited is None:
        visited = set()
    if mod in visited:
        return visited
    path = module_to_path(root, mod)
    if not path.is_file():
        raise ValueError(f"Missing project import {mod}")
    visited.add(mod)
    for imp in imports(path):
        if imp == "Smale5" or imp.startswith("Smale5."):
            collect_local_imports(root, imp, visited)
    return visited


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    errors: list[str] = []

    siegel_free_modules = discover_siegel_free_modules(root)
    for mod in sorted(siegel_free_modules):
        closure = collect_local_imports(root, mod)
        if "Smale5.SiegelBridge" in closure:
            errors.append(f"Module {mod} must not depend on Smale5.SiegelBridge")

    root_closure = collect_local_imports(root, "Smale5")
    if "Smale5.MainTheorems" not in root_closure:
        errors.append("Smale5.lean must import Smale5.MainTheorems")

    shipped = {".".join(p.relative_to(root).with_suffix("").parts)
               for p in (root / "Smale5").rglob("*.lean")} | {"Smale5"}
    for m in sorted(shipped - root_closure):
        errors.append(f"{m} is unreachable from Smale5")
    for m in ("Smale5.Rational.Complete", "Smale5.Paper.Conclusions", "Smale5.Statements",
              "Smale5.Rational.Conclusions", "Smale5.PaperSemantics"):
        if m not in root_closure:
            errors.append(f"Missing public module {m}")
    external = "Statements.EffectiveMordellSharpProvedB"
    public = "Smale5.MainTheorems"
    if imports(root / "Smale5.lean") != (public,):
        errors.append("Smale5 must export the main theorem interface")
    if external not in imports(module_to_path(root, public)):
        errors.append("Missing quantitative Siegel proof")
    for m in sorted(shipped):
        for imp in imports(module_to_path(root, m)):
            if m == public and imp == external:
                continue
            if imp.split(".")[0] not in {"Smale5", "Lean", "Std", "Init", "Mathlib", "Batteries", "Aesop"}:
                errors.append(f"Unexpected dependency {imp} in {m}")

    for target in ("CoreAudit.lean", "Verification/Specifications.lean"):
        if imports(root / target) != ("Smale5",):
            errors.append(f"{target} must use the public import")
    if imports(root / "Verification/SiegelInterface.lean") != (
        "Smale5.Rational.Conclusions", "Statements.EffectiveMordellSharp"
    ):
        errors.append("The interface check must use the original Siegel statement")

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print(f"OK: import audit passed ({len(root_closure)} local modules in Smale5 closure; {len(siegel_free_modules)} Siegel-free module closures checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
