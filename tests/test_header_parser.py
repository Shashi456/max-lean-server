"""Exhaustive unit, compiler-edge-case & corpus tests for `header_parser.py` v2.0."""

from __future__ import annotations

import glob
import json
import os
import unittest
from pathlib import Path

import _shims
_shims.bootstrap_paths_and_shims()
from server.header_parser import RoutingMode, parse_lean_snippet


class TestHeaderParser(unittest.TestCase):
    def test_standard_mathlib(self) -> None:
        code = "import Mathlib\n\nopen MeasureTheory\ntheorem t : 1 + 1 = 2 := rfl\n"
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertTrue(p.is_canonical_mathlib)
        self.assertEqual(p.canonical_header, "import Mathlib")
        self.assertEqual(p.imports, ("Mathlib",))
        self.assertEqual(p.header_line_count, 2)
        self.assertEqual(p.body_col_offset, 0)
        self.assertTrue(p.body.startswith("open MeasureTheory\n"))
        # `line_aligned_body` places `open MeasureTheory` on line 3 (0-indexed line 2), matching original!
        self.assertEqual(
            p.line_aligned_body.splitlines()[2],
            code.splitlines()[2],
        )

    def test_codex_bug1_tab_in_header_routes_whole_file_fresh(self) -> None:
        # Lean 4 rejects literal `\t` at line 1, col 6; parser MUST NOT normalize it to space!
        code = "import\tInit\n#check Nat\n"
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertTrue(p.is_whole_file_fresh)
        self.assertFalse(p.is_empty_header)
        self.assertEqual(p.line_aligned_body, code)

    def test_codex_bug2_multiline_block_comment_before_same_line_body(self) -> None:
        # `rfind("\n")` previously split INSIDE `/- before\nafter -/`!
        code = "import Init /- before\nafter -/ #check Nat"
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertEqual(p.canonical_header, "import Init")
        self.assertEqual(p.header_line_count, 1)
        self.assertEqual(p.body_col_offset, len("after -/ "))
        self.assertEqual(p.body, "         #check Nat")
        # Verify exact 2D (line, col) match in `line_aligned_body`!
        self.assertEqual(
            p.line_aligned_body.splitlines()[1].index("#check Nat"),
            code.splitlines()[1].index("#check Nat"),
        )

    def test_codex_bug3_guillemet_module_with_space_keeps_import_keyword(self) -> None:
        code = "import «A B»\n#check Nat\n"
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertEqual(p.canonical_header, "import «A B»")
        self.assertEqual(p.imports, ("«A B»",))
        self.assertEqual(p.header_line_count, 1)
        self.assertEqual(p.body, "#check Nat\n")

    def test_import_runtime_is_module_name_not_modifier(self) -> None:
        # Lean 4 has no `import runtime Foo` syntax; `import runtime` imports module `runtime`.
        code1 = "import runtime\n#check Nat\n"
        p1 = parse_lean_snippet(code1)
        self.assertEqual(p1.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertEqual(p1.canonical_header, "import runtime")

    def test_module_system_and_duplicate_imports_route_whole_file_fresh(self) -> None:
        # `public import` without `module` emits a Lean header diagnostic -> must run whole-file!
        bad_pub = "public import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n"
        p_bad = parse_lean_snippet(bad_pub)
        self.assertEqual(p_bad.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(p_bad.line_aligned_body, bad_pub)

        mod_code = "module\npublic import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n"
        p_mod = parse_lean_snippet(mod_code)
        self.assertEqual(p_mod.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(p_mod.canonical_header, "module\npublic import Mathlib.Data.Nat.Basic")

        dup_code = "import Mathlib.Data.Nat.Basic\nimport Mathlib.Data.Nat.Basic\n#check Nat\n"
        p_dup = parse_lean_snippet(dup_code)
        self.assertEqual(p_dup.routing_mode, RoutingMode.WHOLE_FILE_FRESH)

    def test_empty_header_vs_parse_error_distinction(self) -> None:
        # Genuine empty header -> EMPTY_HEADER (safe for initialized Init base env)
        clean_empty = "-- comment\n#check Nat\n"
        p_empty = parse_lean_snippet(clean_empty)
        self.assertEqual(p_empty.routing_mode, RoutingMode.EMPTY_HEADER)
        self.assertTrue(p_empty.is_empty_header)
        self.assertFalse(p_empty.is_whole_file_fresh)

        # Unclosed comment before import -> WHOLE_FILE_FRESH (NEVER sent to Init env!)
        unclosed = "/- unclosed comment\nimport Mathlib\n"
        p_unclosed = parse_lean_snippet(unclosed)
        self.assertEqual(p_unclosed.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertFalse(p_unclosed.is_empty_header)
        self.assertTrue(p_unclosed.is_whole_file_fresh)

    def test_multiline_and_nested_comments_before_and_between_imports(self) -> None:
        code = (
            "-- Leading copyright\n"
            "/- Outer comment\n"
            "   import FakeModuleInsideComment\n"
            "   /- Nested inner comment -/\n"
            "   still outer -/\n"
            "  import   Mathlib  -- inline trailing comment\n"
            "theorem real_thm : True := trivial\n"
        )
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertTrue(p.is_canonical_mathlib)
        self.assertEqual(p.canonical_header, "import Mathlib")
        self.assertEqual(p.header_line_count, 6)
        self.assertEqual(p.body, "theorem real_thm : True := trivial\n")
        self.assertEqual(
            p.line_aligned_body.splitlines()[6],
            "theorem real_thm : True := trivial",
        )

    def test_doc_comments_start_body_not_header(self) -> None:
        code1 = "import Mathlib\n/-! # Module doc -/\ntheorem t : True := trivial\n"
        p1 = parse_lean_snippet(code1)
        self.assertTrue(p1.is_canonical_mathlib)
        self.assertTrue(p1.body.startswith("/-! # Module doc -/"))
        self.assertEqual(p1.header_line_count, 1)

        code2 = "/-- Docstring -/\ndef foo := 1\n"
        p2 = parse_lean_snippet(code2)
        self.assertTrue(p2.is_empty_header)
        self.assertEqual(p2.body, code2)

    def test_set_option_before_import_is_not_reordered(self) -> None:
        code = "set_option maxHeartbeats 500000\nimport Mathlib\ntheorem t : True := trivial\n"
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.EMPTY_HEADER)
        self.assertEqual(p.imports, ())
        self.assertEqual(p.body, code)

    def test_identifier_starting_with_import_or_public_def(self) -> None:
        for code in ("def import_helper : Nat := 42\n", "public def foo : Nat := 1\n"):
            p = parse_lean_snippet(code)
            self.assertEqual(p.routing_mode, RoutingMode.EMPTY_HEADER)
            self.assertEqual(p.body, code)

    def test_narrow_multi_imports(self) -> None:
        code = (
            "import Mathlib.Data.Nat.Basic\n"
            "import Mathlib.Tactic.Ring\n"
            "example (a b : Nat) : a + b = b + a := by ring\n"
        )
        p = parse_lean_snippet(code)
        self.assertEqual(p.routing_mode, RoutingMode.CACHED_HEADER)
        self.assertFalse(p.is_canonical_mathlib)
        self.assertEqual(p.imports, ("Mathlib.Data.Nat.Basic", "Mathlib.Tactic.Ring"))
        self.assertEqual(
            p.canonical_header,
            "import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic.Ring",
        )

    def test_line_and_column_alignment_across_corpus(self) -> None:
        samples = [
            "import Mathlib\n\nopen Real\ntheorem a : 1 = 1 := rfl\n",
            "-- lead\nimport Mathlib\nimport Aesop\n/- block\ncomment -/\ntheorem b : True := trivial\n",
            "import Mathlib.Data.Real.Basic\n\n\ndef f (x : ℝ) := x + 1\n",
            "import Mathlib /- inline -/ theorem c : 2 = 2 := rfl\n",
        ]
        corpus_glob = os.environ.get("LEAN_CORPUS_GLOB", "")
        if corpus_glob:
            for f in glob.glob(corpus_glob)[:3]:
                for line in Path(f).read_text().splitlines()[:100]:
                    row = json.loads(line)
                    code = row.get("lean_extracted") or ""
                    if code.strip():
                        samples.append(code)
        for code in samples:
            p = parse_lean_snippet(code)
            orig_lines = code.splitlines()
            aligned_lines = p.line_aligned_body.splitlines()
            if p.routing_mode == RoutingMode.CACHED_HEADER and aligned_lines:
                for idx in range(p.header_line_count + 1, len(aligned_lines)):
                    self.assertEqual(aligned_lines[idx], orig_lines[idx])

    def test_mathlib_closure_equivalence_and_disk_dag_soundness(self) -> None:
        import tempfile
        from pathlib import Path
        from header_parser import resolve_mathlib_closure_from_disk

        with tempfile.TemporaryDirectory() as td:
            proj = Path(td)
            olean_dir = proj / ".lake" / "build" / "lib" / "lean"
            aesop_pkg = proj / ".lake" / "packages" / "aesop"
            aesop_olean = aesop_pkg / ".lake" / "build" / "lib" / "lean"
            olean_dir.mkdir(parents=True)
            (olean_dir / "Mathlib" / "Tactic").mkdir(parents=True)
            aesop_olean.mkdir(parents=True)

            # Root Mathlib.lean imports Mathlib.Tactic.Basic, which imports Aesop & Std
            (proj / "Mathlib.lean").write_text(
                "import Mathlib.Tactic.Basic\n", encoding="utf-8"
            )
            (proj / "Mathlib").mkdir(exist_ok=True)
            (proj / "Mathlib" / "Tactic").mkdir(exist_ok=True)
            (proj / "Mathlib" / "Tactic" / "Basic.lean").write_text(
                "import Aesop\nimport Std\n", encoding="utf-8"
            )
            (aesop_pkg / "Aesop.lean").write_text("-- aesop root\n", encoding="utf-8")

            # Unimported Counterexamples.lean + .olean MUST NOT enter Mathlib's closure!
            (proj / "Counterexamples.lean").write_text("import Mathlib\n", encoding="utf-8")
            (olean_dir / "Counterexamples.olean").write_bytes(b"olean")

            # Compiled .olean artifacts for the actual DAG (notice MissingOlean has no .olean!)
            (olean_dir / "Mathlib.olean").write_bytes(b"olean")
            (olean_dir / "Mathlib" / "Tactic" / "Basic.olean").write_bytes(b"olean")
            (aesop_olean / "Aesop.olean").write_bytes(b"olean")
            (olean_dir / "Std.olean").write_bytes(b"olean")

            closure = resolve_mathlib_closure_from_disk(proj)
            self.assertIn("Mathlib", closure)
            self.assertIn("Mathlib.Tactic.Basic", closure)
            self.assertIn("Aesop", closure)
            self.assertIn("Std", closure)
            self.assertNotIn("Counterexamples", closure)
            self.assertNotIn("Mathlib.BogusNonExistentModule", closure)

            # 1. `agent-prover` & `atp` default augmented header -> Tier-1 equivalent!
            p_aug = parse_lean_snippet(
                "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 400000\nopen Real\ntheorem t : 1 = 1 := rfl\n"
            )
            self.assertFalse(p_aug.is_canonical_mathlib)
            self.assertTrue(p_aug.is_mathlib_closure_equivalent(closure))
            self.assertEqual(p_aug.header_line_count, 3)

            # 2. Reversed order `import Aesop\nimport Mathlib` -> MUST NOT auto-alias (DFS import order differs!),
            #    only eligible under explicit opt-in `import_policy="promote_mathlib"` (`can_promote_to_mathlib`)!
            p_rev = parse_lean_snippet("import Aesop\nimport Mathlib\ntheorem t : 1 = 1 := rfl\n")
            self.assertFalse(p_rev.is_mathlib_closure_equivalent(closure))
            self.assertTrue(p_rev.can_promote_to_mathlib(closure))

            # 3. Nonexistent co-import `import Mathlib\nimport Mathlib.BogusNonExistentModule` -> MUST NOT match Tier-1!
            p_bogus = parse_lean_snippet(
                "import Mathlib\nimport Mathlib.BogusNonExistentModule\ntheorem t : 1 = 1 := rfl\n"
            )
            self.assertFalse(p_bogus.is_mathlib_closure_equivalent(closure))
            self.assertFalse(p_bogus.can_promote_to_mathlib(closure))

            # 4. Unimported disk `.olean` (`Counterexamples`) -> MUST NOT match Tier-1!
            p_ce = parse_lean_snippet(
                "import Mathlib\nimport Counterexamples\ntheorem t : 1 = 1 := rfl\n"
            )
            self.assertFalse(p_ce.is_mathlib_closure_equivalent(closure))

            # 5. Narrow import WITHOUT `import Mathlib` (`import Aesop`) -> MUST NOT auto-widen (`exact`),
            #    but CAN promote under explicit `import_policy="promote_mathlib"`!
            p_narrow = parse_lean_snippet("import Aesop\ntheorem t : 1 = 1 := rfl\n")
            self.assertFalse(p_narrow.is_mathlib_closure_equivalent(closure))
            self.assertTrue(p_narrow.can_promote_to_mathlib(closure))

    def test_zero_shift_padding_option_injection_and_lakefile_parser(self) -> None:
        import tempfile
        from pathlib import Path
        from header_parser import inject_options_into_aligned_body, parse_lakefile_lean_options

        src = "import Mathlib\nimport Aesop\n\ntheorem foo (n : Nat) : n = n := rfl\n"
        p = parse_lean_snippet(src)
        injected, shifted = inject_options_into_aligned_body(
            p, {"autoImplicit": False, "maxHeartbeats": 400000}
        )
        self.assertFalse(shifted)
        # Theorem `foo` starts on line 4 (index 3) in BOTH original `src` and `injected`!
        self.assertEqual(src.splitlines()[3], injected.splitlines()[3])
        self.assertTrue(
            injected.splitlines()[0].startswith("set_option autoImplicit false set_option maxHeartbeats 400000")
        )

        # Injection guard: reject newline / command smuggling in option name or value
        with self.assertRaises(ValueError):
            inject_options_into_aligned_body(p, {"autoImplicit; #eval 1": False})
        with self.assertRaises(ValueError):
            inject_options_into_aligned_body(p, {"autoImplicit": "false\n#eval 1"})

        # Lakefile parser (`af_dataset/lakefile.lean` style)
        with tempfile.TemporaryDirectory() as td:
            lf = Path(td) / "lakefile.lean"
            lf.write_text(
                "leanOptions := #[\n  ⟨`pp.unicode.fun, true⟩,\n  ⟨`autoImplicit, false⟩\n]\n",
                encoding="utf-8",
            )
            opts = parse_lakefile_lean_options(td)
            self.assertEqual(opts, {"pp.unicode.fun": True, "autoImplicit": False})

        # Import-introspection commands (`#min_imports`) skip closure aliasing
        p_intro = parse_lean_snippet(
            "import Mathlib\nimport Aesop\ntheorem t : 1 = 1 := rfl\n#min_imports\n"
        )
        self.assertFalse(p_intro.is_mathlib_closure_equivalent({"Mathlib", "Aesop"}))

        # `inject_options_into_whole_file` inserts AFTER imports on `WHOLE_FILE_FRESH`
        from header_parser import inject_options_into_whole_file

        wf_src = "module\npublic import Mathlib\ntheorem wf_t : x = x := rfl\n"
        p_wf = parse_lean_snippet(wf_src)
        wf_inj, wf_sh = inject_options_into_whole_file(wf_src, p_wf, {"autoImplicit": False})
        self.assertTrue(wf_sh)
        self.assertEqual(
            wf_inj.splitlines(),
            [
                "module",
                "public import Mathlib",
                "set_option autoImplicit false",
                "theorem wf_t : x = x := rfl",
            ],
        )

        # Baked `EMPTY_HEADER` default options omit duplicate injection -> 0 line shift!
        p_emp = parse_lean_snippet("theorem emp_t : 1 = 1 := rfl\n")
        emp_inj, emp_sh = inject_options_into_aligned_body(
            p_emp, {"autoImplicit": False}, baked_options={"autoImplicit": False}
        )
        self.assertFalse(emp_sh)
        self.assertEqual(emp_inj, "theorem emp_t : 1 = 1 := rfl\n")


if __name__ == "__main__":
    unittest.main()
