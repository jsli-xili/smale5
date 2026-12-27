#!/usr/bin/env python3
"""Check that every audited declaration in CoreAudit.lean depends only on standard Lean axioms."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
PRINT_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.'’]+)\s*$", re.MULTILINE)
DEP_RE = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE,
)
NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$", re.MULTILINE)


def read_log(path: Path) -> str:
    raw = path.read_bytes()
    for enc in ("utf-8-sig", "utf-16", "utf-8"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            continue
    return raw.decode("utf-8", errors="replace")


def strip_ansi(text: str) -> str:
    return ANSI_RE.sub("", text)


def validate(source_text: str, log_text: str) -> int:
    expected = PRINT_RE.findall(source_text)
    if not expected:
        raise ValueError("No '#print axioms' directives found in CoreAudit.lean")
    if len(expected) != len(set(expected)):
        raise ValueError("Duplicate '#print axioms' entries in CoreAudit.lean")

    clean_log = strip_ansi(log_text)
    seen: dict[str, set[str]] = {}

    for m in DEP_RE.finditer(clean_log):
        name = m.group(1)
        if name in seen:
            raise ValueError(f"Duplicate axiom output for {name}")
        raw_list = m.group(2).strip()
        axioms = {a.strip() for a in raw_list.split(",") if a.strip()} if raw_list else set()
        seen[name] = axioms

    for m in NONE_RE.finditer(clean_log):
        name = m.group(1)
        if name in seen:
            raise ValueError(f"Duplicate axiom output for {name}")
        seen[name] = set()

    exp_set = set(expected)
    seen_set = set(seen.keys())
    if exp_set != seen_set:
        missing = sorted(exp_set - seen_set)
        extra = sorted(seen_set - exp_set)
        raise ValueError(f"Axiom output mismatch: missing={missing}, extra={extra}")

    for name, axioms in seen.items():
        bad = sorted(axioms - ALLOWED)
        if bad:
            raise ValueError(f"Forbidden axioms for {name}: {bad}")

    return len(seen)


def main() -> int:
    if len(sys.argv) != 3:
        print("Usage: check_axioms.py <CoreAudit.lean> <audit.log>", file=sys.stderr)
        return 2
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    log = read_log(Path(sys.argv[2]))
    count = validate(source, log)
    print(f"OK: {count} audited declarations use only standard Lean axioms.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
