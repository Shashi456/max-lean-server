"""Unit & compiler-edge-case tests for `server/header_parser.py`."""

from __future__ import annotations

import glob
import json
import os
from pathlib import Path
import tempfile
import unittest

import _shims
_shims.bootstrap_paths_and_shims()
from server.header_parser import (
    RoutingMode,
    inject_options_into_aligned_body,
    inject_options_into_whole_file,
    parse_lakefile_lean_options,
    parse_lean_snippet,
    resolve_mathlib_closure_from_disk,
)


class TestHeaderParser(unittest.TestCase):
    def test_header_parsing_edge_cases(self) -> None:
        cases = [
            ("standard_mathlib", "import Mathlib\n\nopen MeasureTheory\ntheorem t : 1 + 1 = 2 := rfl\n", RoutingMode.CACHED_HEADER, "import Mathlib", ("Mathlib",), 2, 0),
            ("tab_in_header", "import\tInit\n#check Nat\n", RoutingMode.WHOLE_FILE_FRESH, None, None, None, None),
            ("multiline_block_same_line_body", "import Init /- before\nafter -/ #check Nat", RoutingMode.CACHED_HEADER, "import Init", ("Init",), 1, len("after -/ ")),
            ("guillemet_space_module", "import «A B»\n#check Nat\n", RoutingMode.CACHED_HEADER, "import «A B»", ("«A B»",), 1, 0),
            ("import_runtime_module", "import runtime\n#check Nat\n", RoutingMode.CACHED_HEADER, "import runtime", ("runtime",), 1, 0),
            ("public_import_no_module", "public import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n", RoutingMode.WHOLE_FILE_FRESH, None, None, None, None),
            ("module_public_import", "module\npublic import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n", RoutingMode.WHOLE_FILE_FRESH, "module\npublic import Mathlib.Data.Nat.Basic", None, None, None),
            ("duplicate_imports", "import Mathlib.Data.Nat.Basic\nimport Mathlib.Data.Nat.Basic\n#check Nat\n", RoutingMode.WHOLE_FILE_FRESH, None, None, None, None),
            ("clean_empty_header", "-- comment\n#check Nat\n", RoutingMode.EMPTY_HEADER, "", (), 0, 0),
            ("unclosed_comment", "/- unclosed comment\nimport Mathlib\n", RoutingMode.WHOLE_FILE_FRESH, None, None, None, None),
            ("nested_comments", "-- lead\n/- outer\n   import Fake\n   /- inner -/\n   end -/\n  import   Mathlib  -- tail\ntheorem ok : True := trivial\n", RoutingMode.CACHED_HEADER, "import Mathlib", ("Mathlib",), 6, 0),
            ("module_doc_body", "import Mathlib\n/-! # doc -/\ntheorem t : True := trivial\n", RoutingMode.CACHED_HEADER, "import Mathlib", ("Mathlib",), 1, 0),
            ("docstring_empty", "/-- Doc -/\ndef foo := 1\n", RoutingMode.EMPTY_HEADER, "", (), 0, 0),
            ("set_option_before_import", "set_option maxHeartbeats 500000\nimport Mathlib\ntheorem t : True := trivial\n", RoutingMode.EMPTY_HEADER, "", (), 0, 0),
            ("ident_starting_import", "def import_helper : Nat := 42\n", RoutingMode.EMPTY_HEADER, "", (), 0, 0),
            ("public_def_empty", "public def foo : Nat := 1\n", RoutingMode.EMPTY_HEADER, "", (), 0, 0),
            ("narrow_multi_imports", "import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic.Ring\nexample (a b : Nat) : a + b = b + a := by ring\n", RoutingMode.CACHED_HEADER, "import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic.Ring", ("Mathlib.Data.Nat.Basic", "Mathlib.Tactic.Ring"), 2, 0),
        ]
        for name, code, mode, canon, imports, hlines, col_off in cases:
            with self.subTest(case=name):
                p = parse_lean_snippet(code)
                self.assertEqual(p.routing_mode, mode)
                if canon is not None:
                    self.assertEqual(p.canonical_header, canon)
                if imports is not None:
                    self.assertEqual(p.imports, imports)
                if hlines is not None:
                    self.assertEqual(p.header_line_count, hlines)
                if col_off is not None:
                    self.assertEqual(p.body_col_offset, col_off)
                if mode == RoutingMode.WHOLE_FILE_FRESH:
                    self.assertTrue(p.is_whole_file_fresh)
                    self.assertFalse(p.is_empty_header)
                    self.assertEqual(p.line_aligned_body, code)

        # Exact 2D alignment check on multiline block comment before same-line body
        c_ml = "import Init /- before\nafter -/ #check Nat"
        p_ml = parse_lean_snippet(c_ml)
        self.assertEqual(p_ml.body, "         #check Nat")
        self.assertEqual(p_ml.line_aligned_body.splitlines()[1].index("#check Nat"), c_ml.splitlines()[1].index("#check Nat"))

        # Doc comment starts body; standard mathlib flag true only on single `import Mathlib`
        self.assertTrue(parse_lean_snippet("import Mathlib\n/-! doc -/\n").body.startswith("/-! doc -/"))
        self.assertTrue(parse_lean_snippet("import Mathlib\ntheorem t : 1 = 1 := rfl\n").is_canonical_mathlib)
        self.assertFalse(parse_lean_snippet("import Mathlib.Data.Nat.Basic\n").is_canonical_mathlib)

    def test_line_and_column_alignment_across_corpus(self) -> None:
        samples = [
            "import Mathlib\n\nopen Real\ntheorem a : 1 = 1 := rfl\n",
            "-- lead\nimport Mathlib\nimport Aesop\n/- block\ncomment -/\ntheorem b : True := trivial\n",
            "import Mathlib.Data.Real.Basic\n\n\ndef f (x : ℝ) := x + 1\n",
            "import Mathlib /- inline -/ theorem c : 2 = 2 := rfl\n",
        ]
        if corpus_glob := os.environ.get("LEAN_CORPUS_GLOB", ""):
            for f in glob.glob(corpus_glob)[:3]:
                for line in Path(f).read_text().splitlines()[:100]:
                    if (code := (json.loads(line).get("lean_extracted") or "")).strip():
                        samples.append(code)
        for code in samples:
            p = parse_lean_snippet(code)
            orig, aligned = code.splitlines(), p.line_aligned_body.splitlines()
            if p.routing_mode == RoutingMode.CACHED_HEADER and aligned:
                for idx in range(p.header_line_count + 1, len(aligned)):
                    self.assertEqual(aligned[idx], orig[idx])

    def test_mathlib_closure_equivalence_and_disk_dag_soundness(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td)
            olean_dir = proj / ".lake" / "build" / "lib" / "lean"
            aesop_pkg = proj / ".lake" / "packages" / "aesop"
            aesop_olean = aesop_pkg / ".lake" / "build" / "lib" / "lean"
            for d in (olean_dir / "Mathlib" / "Tactic", aesop_olean, proj / "Mathlib" / "Tactic"):
                d.mkdir(parents=True, exist_ok=True)
            (proj / "Mathlib.lean").write_text("import Mathlib.Tactic.Basic\n", encoding="utf-8")
            (proj / "Mathlib" / "Tactic" / "Basic.lean").write_text("import Aesop\nimport Std\n", encoding="utf-8")
            (aesop_pkg / "Aesop.lean").write_text("-- aesop root\n", encoding="utf-8")
            (proj / "Counterexamples.lean").write_text("import Mathlib\n", encoding="utf-8")
            for p_o in (olean_dir / "Mathlib.olean", olean_dir / "Mathlib" / "Tactic" / "Basic.olean", aesop_olean / "Aesop.olean", olean_dir / "Std.olean", olean_dir / "Counterexamples.olean"):
                p_o.write_bytes(b"olean")

            closure = resolve_mathlib_closure_from_disk(proj)
            for m in ("Mathlib", "Mathlib.Tactic.Basic", "Aesop", "Std"):
                self.assertIn(m, closure)
            self.assertNotIn("Counterexamples", closure)

            checks = [
                ("import Mathlib\nimport Aesop\n\nopen Real\ntheorem t : 1 = 1 := rfl\n", True, True),
                ("import Aesop\nimport Mathlib\ntheorem t : 1 = 1 := rfl\n", False, True),
                ("import Mathlib\nimport Mathlib.BogusNonExistentModule\ntheorem t : 1 = 1 := rfl\n", False, False),
                ("import Mathlib\nimport Counterexamples\ntheorem t : 1 = 1 := rfl\n", False, False),
                ("import Aesop\ntheorem t : 1 = 1 := rfl\n", False, True),
            ]
            for code, expect_eq, expect_prom in checks:
                p = parse_lean_snippet(code)
                self.assertEqual(p.is_mathlib_closure_equivalent(closure), expect_eq)
                self.assertEqual(p.can_promote_to_mathlib(closure), expect_prom)

    def test_zero_shift_option_injection_and_lakefile_parser(self) -> None:
        src = "import Mathlib\nimport Aesop\n\ntheorem foo (n : Nat) : n = n := rfl\n"
        p = parse_lean_snippet(src)
        injected, shifted = inject_options_into_aligned_body(p, {"autoImplicit": False, "maxHeartbeats": 400000})
        self.assertFalse(shifted)
        self.assertEqual(src.splitlines()[3], injected.splitlines()[3])
        self.assertTrue(injected.splitlines()[0].startswith("set_option autoImplicit false set_option maxHeartbeats 400000"))

        with self.assertRaises(ValueError):
            inject_options_into_aligned_body(p, {"autoImplicit; #eval 1": False})
        with self.assertRaises(ValueError):
            inject_options_into_aligned_body(p, {"autoImplicit": "false\n#eval 1"})

        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "lakefile.lean").write_text("leanOptions := #[\n  ⟨`pp.unicode.fun, true⟩,\n  ⟨`autoImplicit, false⟩\n]\n", encoding="utf-8")
            self.assertEqual(parse_lakefile_lean_options(td), {"pp.unicode.fun": True, "autoImplicit": False})

        self.assertFalse(parse_lean_snippet("import Mathlib\nimport Aesop\n#min_imports\n").is_mathlib_closure_equivalent({"Mathlib", "Aesop"}))

        wf_src = "module\npublic import Mathlib\ntheorem wf_t : x = x := rfl\n"
        wf_inj, wf_sh = inject_options_into_whole_file(wf_src, parse_lean_snippet(wf_src), {"autoImplicit": False})
        self.assertTrue(wf_sh)
        self.assertEqual(wf_inj.splitlines(), ["module", "public import Mathlib", "set_option autoImplicit false", "theorem wf_t : x = x := rfl"])

        emp_inj, emp_sh = inject_options_into_aligned_body(parse_lean_snippet("theorem emp_t : 1 = 1 := rfl\n"), {"autoImplicit": False}, baked_options={"autoImplicit": False})
        self.assertFalse(emp_sh)
        self.assertEqual(emp_inj, "theorem emp_t : 1 = 1 := rfl\n")


if __name__ == "__main__":
    unittest.main()
