#!/usr/bin/env python3
"""Regression tests for axiom-log and source audit scripts."""

import tempfile
import unittest
from pathlib import Path

from check_axioms import read_log, validate
from check_imports import imports
from check_vendor import check_graph, check_files
from check_source import strip_comments, PARTIAL_DEF_RE

SOURCE = "#print axioms Smale5.foo\n#print axioms Smale5.bar\n"
GOOD = (
    "'Smale5.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    "'Smale5.bar' does not depend on any axioms\n"
)


class AuditTests(unittest.TestCase):
    def test_allowed(self):
        self.assertEqual(validate(SOURCE, GOOD), 2)

    def test_empty_axioms(self):
        self.assertEqual(
            validate(SOURCE, GOOD.replace("[propext, Classical.choice, Quot.sound]", "[]")),
            2,
        )

    def test_multiline(self):
        self.assertEqual(
            validate(SOURCE, GOOD.replace("Classical.choice,", "Classical.choice,\n  ")),
            2,
        )

    def test_missing(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.splitlines()[0])

    def test_duplicate_log_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + GOOD)

    def test_duplicate_source_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE + SOURCE, GOOD)

    def test_extra(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + "'Smale5.baz' does not depend on any axioms\n")

    def test_sorry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "sorryAx"))

    def test_custom_axiom(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "Smale5.unproven"))

    def test_encodings(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "log"
            for enc in ("utf-8", "utf-8-sig", "utf-16"):
                path.write_bytes(GOOD.encode(enc))
                self.assertEqual(validate(SOURCE, read_log(path)), 2)

    def test_ansi(self):
        self.assertEqual(validate(SOURCE, "\x1b[32m" + GOOD + "\x1b[0m"), 2)

    def test_strip_comments(self):
        code = "-- sorry\n/- axiom foo -/\ntheorem ok : True := trivial\n"
        stripped = strip_comments(code)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("axiom", stripped)
        self.assertIn("theorem ok", stripped)


    def test_private_partial_def_is_detected(self):
        code = "private partial def solveBitPoly (n : Nat) : Nat := n\\n"
        self.assertEqual(PARTIAL_DEF_RE.findall(code), ["solveBitPoly"])


class DependencyTests(unittest.TestCase):
    def test_graph(self):
        graph = {"Joint": ["P.A", "P.B"], "P.A": ["P.B", "Init"], "P.B": ["Mathlib.X"]}
        self.assertEqual(check_graph(graph, "Joint"), 3)

    def test_missing_import(self):
        with self.assertRaisesRegex(SystemExit, "Missing upstream"):
            check_graph({"Joint": ["P.Unknown"]}, "Joint")

    def test_extra_file(self):
        with self.assertRaisesRegex(SystemExit, "Unreachable"):
            check_graph({"Joint": [], "P.Unrelated": []}, "Joint")

    def test_changed_vendor_file(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            (base / "Proof.lean").write_text("-- changed", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "SHA-256 mismatch"):
                check_files(base, {"Proof.lean": "0" * 64})

    def test_commented_imports(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Imports.lean"
            path.write_text("/-\nimport Smale5.Bogus\n-/\npublic import Smale5.Real\n", encoding="utf-8")
            self.assertEqual(imports(path), ("Smale5.Real",))


if __name__ == "__main__":
    unittest.main()
