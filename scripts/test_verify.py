"""Tests of the audit-output parser; independent of Lean."""
import unittest
from verify import parse_audits, static_checks

class ParserTests(unittest.TestCase):
    def test_accepts_standard(self):
        result = parse_audits("'Demo.theorem' depends on axioms: [propext, Classical.choice, Quot.sound]\n", ["Demo.theorem"])
        self.assertEqual(len(result), 1)

    def test_accepts_no_axioms(self):
        self.assertEqual(parse_audits("'Demo.theorem' does not depend on any axioms\n", ["Demo.theorem"])[0]["axioms"], [])

    def test_rejects_sorry_ax(self):
        with self.assertRaises(RuntimeError):
            parse_audits("'Demo.theorem' depends on axioms: [sorryAx]\n", ["Demo.theorem"])

    def test_rejects_custom_axiom(self):
        with self.assertRaises(RuntimeError):
            parse_audits("'Demo.theorem' depends on axioms: [custom_axiom]\n", ["Demo.theorem"])

    def test_rejects_missing_report(self):
        with self.assertRaises(RuntimeError):
            parse_audits("", ["Demo.theorem"])

    def test_rejects_duplicate_report(self):
        with self.assertRaises(RuntimeError):
            parse_audits("'Demo.theorem' depends on axioms: [propext]\n"*2, ["Demo.theorem"])

    def test_rejects_sorry_warning(self):
        with self.assertRaises(RuntimeError):
            parse_audits("warning: declaration uses 'sorry'\n'Demo.theorem' depends on axioms: [propext]\n", ["Demo.theorem"])

    def test_source_integrity(self):
        static_checks()

if __name__ == "__main__":
    unittest.main()
