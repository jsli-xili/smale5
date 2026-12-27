#!/usr/bin/env python3
"""Scan Lean sources for forbidden keywords, axioms, sorries, and unsafe escapes."""

from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"@\[[^\]]*implemented_by"), "implemented_by"),
    (re.compile(r"@\[[^\]]*extern"), "extern"),
    (re.compile(r"\bopaque\b"), "opaque"),
]

PARTIAL_DEF_RE = re.compile(
    r"^\s*(?:(?:private|protected)\s+)?partial\s+def\s+([A-Za-z0-9_'.]+)",
    re.MULTILINE,
)

# This helper is a recursive tactic metaprogram, not a theorem-level declaration.
# The tactic-generated proof terms are checked by Lean's kernel.
ALLOWED_PARTIALS = {
    "Smale5/Machine/BitPolyTactic.lean": {"solveBitPoly"},
}


def strip_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if text[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def check_repo(root: Path) -> tuple[list[str], list[str]]:
    errors: list[str] = []
    allowed_partial_notes: list[str] = []
    files = sorted(set(
        list((root / "Smale5").rglob("*.lean"))
        + list(root.glob("*.lean")) + list((root / "Verification").rglob("*.lean"))
        + [root / "Smale5.lean", root / "CoreAudit.lean",
           root / "Verification" / "Specifications.lean",
           root / "Smale5" / "MainTheorems.lean"]
    ))
    for path in files:
        if not path.exists():
            errors.append(f"Missing required Lean file: {path}")
            continue
        code = strip_comments(path.read_text(encoding="utf-8"))
        rel = path.relative_to(root).as_posix()
        for rx, label in FORBIDDEN:
            if rx.search(code):
                errors.append(f"Forbidden construct '{label}' found in {rel}")
        for match in PARTIAL_DEF_RE.finditer(code):
            name = match.group(1)
            if name in ALLOWED_PARTIALS.get(rel, set()):
                allowed_partial_notes.append(f"{rel}: {name} (tactic metaprogram allowlist)")
            else:
                errors.append(f"Unapproved partial definition '{name}' found in {rel}")
    return errors, allowed_partial_notes

def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    errors, allowed_partial_notes = check_repo(root)
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print("OK: first-party source audit passed (no sorry, admit, custom axiom, native_decide, unsafe, opaque, extern, or implemented_by escapes).")
    for note in allowed_partial_notes:
        print(f"NOTE: explicitly allowed partial definition: {note}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
