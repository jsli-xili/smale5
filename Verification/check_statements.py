#!/usr/bin/env python3
"""Verify that locked declarations in Verification/statement_lock.json match Lean sources up to whitespace."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from check_source import strip_comments


def normalize(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    lock_path = root / "Verification" / "statement_lock.json"
    locks: dict[str, str] = json.loads(lock_path.read_text(encoding="utf-8"))

    errors: list[str] = []
    for key, expected in locks.items():
        rel_file, _decl = key.split(":", 1)
        src_path = root / rel_file
        if not src_path.exists():
            errors.append(f"Locked file missing: {rel_file}")
            continue
        src_norm = normalize(strip_comments(src_path.read_text(encoding="utf-8")))
        exp_norm = normalize(strip_comments(expected))
        if exp_norm not in src_norm:
            errors.append(f"Statement lock mismatch for {key}")

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print(f"OK: {len(locks)} locked statements matched up to whitespace.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
