#!/usr/bin/env python3
"""Exercise the verification checks on a temporary copy, without Lean or Lake."""
import functools
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

sys.dont_write_bytecode = True
import checks

ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "scripts/check-sources.py"))["check"]
parse_reports = runpy.run_path(str(ROOT / "scripts/check-axioms.py"))["parse_reports"]
parse_terms = runpy.run_path(str(ROOT / "scripts/check-terms.py"))["parse_report"]


def expect_failure(label, function):
    try:
        function()
    except (ValueError, OSError, KeyError, TypeError):
        print(f"PASS {label} (rejected)")
    else:
        raise AssertionError(f"{label}: mutation accepted")


@contextmanager
def changed(root, edits):
    originals = {}
    try:
        for name, text in edits.items():
            path = root / name
            originals[path] = path.read_bytes() if path.exists() else None
            path.write_text(text, encoding="utf-8")
        yield
    finally:
        for path, data in originals.items():
            if data is None:
                path.unlink()
            else:
                path.write_bytes(data)


def source_tests(root):
    def read(name):
        return (root / name).read_text(encoding="utf-8")

    def fails(label, edits):
        with changed(root, edits):
            expect_failure(label, lambda: check(root))

    lib = "BoundaryLayers/Defs/Main/Geometry.lean"
    for label, addition in {
        "ordinary sorry": "theorem bad : False := by sorry",
        "qualified sorryAx": "theorem bad : False := _root_.sorryAx False false",
        "middle name component": "theorem bad : False := Foo.sorryAx.bar",
        "quoted sorryAx": "theorem bad : False := _root_.«sorryAx» False false",
        "quoted option": "set_option debug.«skipKernelTC» true in\ntheorem bad : True := True.intro",
        "other option": "set_option maxRecDepth 100000 in\ntheorem bad : True := True.intro",
        "interpolation": 'def bad : String := s!"{(show Nat from by sorry)}"',
        "string with comment markers": 'def bad := "--"\ntheorem bad : False := by sorry',
        "escape in string": r'def bad := "\u0073orry"',
        "docstring which looks like a closed comment": "/--/\ndef bad := 1\n-- -/ axiom bad : False",
        "closed comment which looks open": "/-/-/ axiom bad : False\n/- -/ -/ -/",
        "comment markers inside of a token": "def bad := 1 //-1\naxiom worse : False -- -/",
        "comment markers in quoted identifier": "def «/-» := 0\ntheorem bad : False := by sorry",
        "macro": 'macro "hole" : term => `(sorry)',
        "elaborator": 'elab "hole" : term => pure default',
        "elaborator attribute": "@[command_elab foo] def bad := default",
        "initialize": "initialize bad : Nat ← pure 0",
        "run_cmd": "run_cmd pure ()",
        "run_tac": "theorem bad : True := by run_tac pure ()",
        "eval": "#eval 1",
        "local notation": 'local notation "hole" => True.intro',
        "local open": "open Lean in\nset_option debug.skipKernelTC true",
        "multiline local open": "open Classical\n  Set in\ntheorem bad : True := True.intro",
        "nested local open": "open Classical in\n  open Set in\n  theorem bad : True := True.intro",
        "renamed open": "open Lean renaming sorryAx → hole",
    }.items():
        fails(label, {lib: read(lib) + "\n" + addition + "\n"})

    fails("root Lean file", {"Extra.lean": "axiom bad : False\n"})
    fails("unexpected root module without forbidden words", {"Extra.lean": "def x := 1\n"})
    fails("scripts Lean file", {"scripts/Extra.lean": "module\n"})
    fails("Lake axiom", {"lakefile.lean": read("lakefile.lean") + "\naxiom bad : False\n"})
    fails("Lake arguments", {"lakefile.lean": read("lakefile.lean").replace(
        "  leanOptions", '  moreLeanArgs := #["-Ddebug.skipKernelTC=true"]\n  leanOptions')})
    fails("Lake option", {"lakefile.lean": read("lakefile.lean").replace(
        "`autoImplicit, false", "`debug.skipKernelTC, true")})
    fails("alternate Lake configuration", {"lakefile.toml": 'name = "Other"\n'})
    fails("shipped probe axiom", {"scripts/Axioms.lean": "axiom bad : False\n"})

    names = ["BoundaryLayers." + n for ns in checks.manifest(root).values() for n in ns]
    forged = "".join(f"#eval IO.println \"'{n}' does not depend on any axioms\"\n" for n in names)
    probe = "import Lean\n" + "".join(f"axiom {n} : False\n#print axioms {n}\n" for n in names)
    fails("probe with forged reports", {"scripts/Axioms.lean": probe + forged})
    fails("probe without forged reports", {"scripts/Axioms.lean": probe})

    base = "Comparator/AKMP/"
    copies = [base + name + ".lean" for name in ("Challenge", "SolutionBasic")]
    fails("library imports in both definition copies", {
        name: read(name).replace("module\n", "module\npublic import BoundaryLayers.Defs.Main.Convergence\n")
        for name in copies})
    fails("split library import in both copies", {
        name: read(name).replace("module\n", "module\npublic import\n BoundaryLayers.Defs.Main.Convergence\n")
        for name in copies})
    fails("extra Mathlib import in both copies", {
        name: read(name).replace("module\n", "module\npublic import Mathlib\n") for name in copies})
    fails("changed library definition", {
        lib: read(lib).replace("def basis", "def anotherBasis")})
    fails("changed Challenge definition", {copies[0]: read(copies[0]).replace("def akmpBase", "def otherBase")})
    fails("changed definition in both copies", {
        name: read(name).replace("if d = 2 then 1 / 3", "if d = 2 then 1 / 4") for name in copies})
    fails("missing definition in both copies", {
        name: read(name).replace("def akmpBase (d : ℕ) : ℝ := if d = 2 then 1 / 3 else if d = 3 then 2 / 3 else 1", "")
        for name in copies})
    fails("changed Stmt in both copies", {
        name: read(name).replace("2 ≤ d → 0 < m", "3 ≤ d → 0 < m") for name in copies})
    fails("changed opening context in both copies", {
        name: read(name).replace("open MeasureTheory Set Filter", "open MeasureTheory Set") for name in copies})
    old = "def akmpBase (d : ℕ) : ℝ := if d = 2 then 1 / 3 else if d = 3 then 2 / 3 else 1"
    fails("definition hidden from the scan in both copies", {
        name: read(name).replace(old, "/--/\n" + old + "\n-- -/ def akmpBase (d : ℕ) : ℝ := 1") for name in copies})
    fails("changed theorem type", {copies[0]: read(copies[0]).replace(
        "AKMP.Theorem11.Stmt := sorry", "True := sorry")})
    fails("extra Challenge sorry", {copies[0]: read(copies[0]) + "\ntheorem bad : True := sorry\n"})
    fails("missing Challenge sorry", {copies[0]: read(copies[0]).replace(":= sorry", ":= by trivial")})
    fails("extra comparator module", {base + "Extra.lean": "module\n"})

    config = base + "comparator.json"
    for label, fields in {
        "definition hole": {"definition_names": ["BoundaryLayersComparator.Elliptic"]},
        "extra sandbox field": {"sandbox": False},
        "extra kernel field": {"external_kernels": {}},
        "changed theorem list": {"theorem_names": []},
        "changed module": {"challenge_module": "BoundaryLayers"},
        "extra axiom": {"permitted_axioms": sorted(checks.AXIOMS | {"bad"})},
        "duplicate axiom": {"permitted_axioms": sorted(checks.AXIOMS) + ["propext"]},
        "disabled kernel": {"enable_nanoda": False},
    }.items():
        data = json.loads(read(config))
        data.update(fields)
        fails(label, {config: json.dumps(data)})
    fails("duplicate config key", {config: read(config).replace(
        '"definition_names": []', '"definition_names": ["bad"], "definition_names": []')})

    base = "Comparator/Lipschitz/"
    copies = [base + name + ".lean" for name in ("Challenge", "SolutionBasic")]
    lib_lip = "BoundaryLayers/Defs/Main/Lipschitz.lean"
    stmt_lip = "BoundaryLayers/Statements/Main/Lipschitz.lean"
    fails("Lipschitz changed coefficient in both copies", {
        name: read(name).replace("/ 50", "/ 51") for name in copies})
    fails("Lipschitz changed representative in both copies", {
        name: read(name).replace("v =ᵐ[surface Ω] u", "v = u") for name in copies})
    fails("Lipschitz changed dimension in both copies", {
        name: read(name).replace("2 ≤ d → ∃ k", "3 ≤ d → ∃ k") for name in copies})
    fails("Lipschitz changed sharpness in both copies", {
        name: read(name).replace("¬ DifferentiableWithinAt", "DifferentiableWithinAt")
        for name in copies})
    fails("Lipschitz missing ball existence in both copies", {
        name: read(name).replace("(∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧", "")
        for name in copies})
    index = "⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩"
    fails("Lipschitz tactic proof of an index bound in both copies", {
        name: read(name).replace(index, "⟨0, by omega⟩") for name in copies})
    fails("Lipschitz changed index in both copies", {
        name: read(name).replace(index, "⟨1, hd⟩") for name in copies})
    fails("Lipschitz changed context in both copies", {
        name: read(name).replace("open scoped BigOperators ENNReal ContDiff",
                                 "open scoped BigOperators ContDiff") for name in copies})
    fails("Lipschitz changed library definition", {
        lib_lip: read(lib_lip).replace("/ 50", "/ 51")})
    fails("Lipschitz changed library statement", {
        stmt_lip: read(stmt_lip).replace("2 ≤ d → ∃ k", "3 ≤ d → ∃ k")})
    fails("Lipschitz unlisted main statement", {
        stmt_lip: read(stmt_lip).replace("end BoundaryLayers",
                                        "def Lipschitz.Extra.Stmt : Prop := True\n\nend BoundaryLayers")})
    fails("Lipschitz wrong theorem type", {
        copies[0]: read(copies[0]).replace("Lipschitz.Sharp.Stmt := sorry",
                                          "Lipschitz.Neumann.Stmt := sorry")})
    fails("Lipschitz missing Challenge hole", {
        copies[0]: read(copies[0]).replace("Lipschitz.Sharp.Stmt := sorry",
                                          "Lipschitz.Sharp.Stmt := by trivial")})
    fails("Lipschitz extra Challenge hole", {
        copies[0]: read(copies[0]) + "\ntheorem extra : True := sorry\n"})
    solution = base + "Solution.lean"
    fails("Lipschitz missing solution theorem", {
        solution: read(solution).replace("public theorem Lipschitz.Sharp.proof",
                                         "public theorem Lipschitz.Other.proof")})
    fails("Lipschitz extra solution hypothesis", {
        solution: read(solution).replace(
            "public theorem Lipschitz.Dirichlet.proof :",
            "public theorem Lipschitz.Dirichlet.proof (_extra : False) :")})
    fails("Lipschitz library proof hole", {
        stmt_lip: read(stmt_lip) + "\ntheorem bad : True := sorry\n"})
    config = base + "comparator.json"
    data = json.loads(read(config))
    data["theorem_names"].pop()
    fails("Lipschitz missing configured theorem", {config: json.dumps(data)})
    data = checks.manifest(root)
    data["Lipschitz"].pop()
    fails("Lipschitz missing manifest theorem", {"scripts/theorems.json": json.dumps(data)})
    data = checks.manifest(root)
    del data["Lipschitz"]
    fails("Lipschitz missing manifest group", {"scripts/theorems.json": json.dumps(data)})

    base = "Comparator/Expansion/"
    copies = [base + name + ".lean" for name in ("Challenge", "SolutionBasic")]
    fails("Expansion changed definition in both copies", {
        name: read(name).replace("if i = j then 1 else 0", "if i = j then 2 else 0") for name in copies})
    # Used only as `Ω.dist`, so found by following field access.
    dist = "def SmoothDomain.dist (Ω : SmoothDomain d) (x : Point d) : ℝ := Metric.infDist x Ω.boundary"
    assert all(dist in read(name) for name in copies)
    fails("Expansion missing field-access definition in both copies", {
        name: read(name).replace(dist, "") for name in copies})

    base = "Comparator/Structure/"
    copies = [base + name + ".lean" for name in ("Challenge", "SolutionBasic")]
    for label, old, new in [
        ("changed exponent", "BesovBound (1 + D / p.toReal) p J)", "BesovBound (2 + D / p.toReal) p J)"),
        ("changed structure field", "‖iteratedFDeriv ℝ j K₀ z‖ ≤ C j 0", "‖iteratedFDeriv ℝ j K₀ z‖ ≤ C 0 j"),
        ("changed definition in an inner namespace", "o.tangent.comp (ContinuousLinearMap.fst ℂ U U) - o.normal",
         "o.tangent.comp (ContinuousLinearMap.fst ℂ U U) + o.normal"),
        ("missing variable of an inner namespace", "variable (o : LayerOps U W G)\n", ""),
        ("missing inner namespace", "namespace Kink\n\nvariable {d : ℕ}", "variable {d : ℕ}"),
        ("renamed inner namespace", "namespace LayerOps", "namespace Layer"),
        ("missing definition used only relative to its namespace",
         "def flux : U × U →L[ℂ] G := o.coeff.comp o.gradient", ""),
        ("changed first statement", "1 ≤ D → 0 < m → StructureEstimate (Fin m)",
         "2 ≤ D → 0 < m → StructureEstimate (Fin m)"),
        ("changed cone formula", "h n = average fun θ => inner ℝ (f' θ) (traceFlux A n v θ)", "h n = h n"),
        ("changed linear term of the cone formula", "∀ ω, L ω = layerGreen A (direction k) ω v v'",
         "∀ ω, L ω = L ω"),
        ("missing recursion step", "  | i :: is, u => derivCoord i (cellDerivs is u)\n", ""),
        ("tactic proof of an index bound", "0 < x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩",
         "0 < x ⟨0, by omega⟩"),
        ("changed index of the laminate", "(x ⟨1, hd⟩ / axisDistance hd x)", "(x ⟨0, hd⟩ / axisDistance hd x)"),
        ("changed tactic proof", "simp [phaseNormal, mul_add]", "simp [phaseNormal, mul_add, mul_comm]"),
    ]:
        assert all(old in read(name) for name in copies), label
        fails(f"Structure {label} in both copies", {name: read(name).replace(old, new) for name in copies})
        fails(f"Structure {label} in the Challenge", {copies[0]: read(copies[0]).replace(old, new)})
    cones = "BoundaryLayers/Statements/Main/Cones.lean"
    fails("Structure changed library statement", {
        cones: read(cones).replace("LayerLimit A (direction k) f φ ∧", "LayerLimit A (direction k) f φ ∨")})
    fails("Structure unlisted main statement", {cones: read(cones).replace(
        "end BoundaryLayers", "def ConeFormula.Extra.Stmt : Prop := True\n\nend BoundaryLayers")})
    fails("statement file of no group", {
        "BoundaryLayers/Statements/Main/Extra.lean": read(cones).replace("ConeFormula", "Extra")})
    data = checks.manifest(root)
    data["Structure"].remove("ConeFormula.Neumann.proof")
    fails("Structure missing manifest theorem", {"scripts/theorems.json": json.dumps(data)})

    # Proof files may use further local names and notations, but these are scanned, and the definitions may not.
    proof = "BoundaryLayers/Proofs/Regularity/Theorems.lean"
    allowed = ("open Classical in\ntheorem extra : True := True.intro\n",
               'local notation "hole\'" => True.intro\ntheorem extra : True := hole\'\n')
    for text in allowed:
        with changed(root, {proof: read(proof) + "\n" + text}):
            check(root)
    print("PASS local names in a proof file (accepted)")
    for label, text in {
        "sorry": 'local notation "hole" => sorry',
        "sorryAx": 'local notation "hole" => sorryAx _ false',
        "global": 'notation "hole" => True.intro',
        "second string": 'local notation "hole" => "sorry"',
        "command after": 'local notation "hole" => True.intro\naxiom bad : False',
    }.items():
        fails(f"notation in a proof file: {label}", {proof: read(proof) + "\n" + text + "\n"})
    fails("renamed open in a proof file", {
        proof: read(proof) + "\nopen Lean renaming sorryAx → hole in\ntheorem bad : True := True.intro\n"})
    fails("option in a proof file", {
        proof: read(proof) + "\nopen Lean in\nset_option debug.skipKernelTC true\n"})
    kernel = "BoundaryLayers/Defs/Regularity/Kernel.lean"
    for text in allowed:
        fails("local name in a definition file", {kernel: read(kernel) + "\n" + text})

    link = root / "docs" / "link"
    link.symlink_to(root / "BoundaryLayers.lean")
    try:
        expect_failure("symbolic link outside Lean directories", lambda: check(root))
    finally:
        link.unlink()
    nested = root / "docs" / ".lake"
    nested.mkdir()
    try:
        fails("Lean file in nested build directory", {"docs/.lake/Extra.lean": "module\n"})
    finally:
        nested.rmdir()
    # Comments, including nested block comments, are allowed.
    with changed(root, {lib: read(lib) + "\n/- sorry /- axiom -/ #eval -/\n-- unsafe\n"}):
        check(root)
        print("PASS nested and line comments (accepted)")


def axiom_tests(root):
    names = ["BoundaryLayers." + n for ns in checks.manifest(root).values() for n in ns]
    # A recorded Lean report. Substitute the manifest names so the same
    # report tests cover new groups.
    recorded_name = "BoundaryLayers.AKMP.Theorem11.proof"
    recorded = "'BoundaryLayers.AKMP.Theorem11.proof' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    assert parse_reports([recorded_name], recorded, "", 0)[recorded_name] == [
        "propext", "Classical.choice", "Quot.sound"]
    good = "".join(recorded.replace(recorded_name, n) for n in names)
    forged = "".join(f"'{n}' does not depend on any axioms\n" for n in names)
    bad = "".join(f"'{n}' depends on axioms: [{n}]\n" for n in names)
    assert len(parse_reports(names, good, "", 0)) == len(names)
    assert len(parse_reports(names, forged, "", 0)) == len(names)
    sharp = "BoundaryLayers.Lipschitz.Sharp.proof"
    sharp_report = recorded.replace(recorded_name, sharp)
    expect_failure("Lipschitz missing axiom report",
                   lambda: parse_reports(names, good.replace(sharp_report, ""), "", 0))
    expect_failure("Lipschitz sorry axiom report",
                   lambda: parse_reports(names, good.replace(
                       sharp_report, f"'{sharp}' depends on axioms: [sorryAx]\n"), "", 0))
    print("PASS axiom report controls (accepted)")
    for label, out, err, rc in [
        ("forbidden axioms plus forged reports", bad + forged, "", 0),
        ("forbidden axioms without forged reports", bad, "", 0),
        ("forged reports before forbidden axioms", forged + bad, "", 0),
        ("duplicate reports", good + forged, "", 0),
        ("reversed duplicate reports", forged + good, "", 0),
        ("unanchored report", "prefix " + good, "", 0),
        ("trailing report text", good.rstrip() + " suffix\n", "", 0),
        ("missing report", good.split("\n", 1)[1], "", 0),
        ("unknown report", good + "'Extra' does not depend on any axioms\n", "", 0),
        ("unexpected stdout", good + "warning: extra\n", "", 0),
        ("blank output line", good + "\n", "", 0),
        ("unexpected stderr", good, "warning: extra\n", 0),
        ("Lean failure", good, "", 1),
    ]:
        expect_failure(label, lambda: parse_reports(names, out, err, rc))


def dispatch_tests(root, tmp):
    bin_dir = tmp / "bin"
    bin_dir.mkdir()
    called = tmp / "called"
    for name, body in {
        "lean": 'printf "%s\\n" "$TEST_PREFIX"',
        "lake": 'test "$1" = comparator && test "$2" = --config\ncp "$3" "$TEST_CALLED"\nexit 42',
        "bwrap": "exit 0",
        "leanexport": "exit 0",
        "nanoda_bin": "exit 0",
        "con-ron": "exit 0",
    }.items():
        p = bin_dir / name
        p.write_text("#!/bin/bash\nset -e\n" + body + "\n", encoding="utf-8")
        p.chmod(0o755)
    env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
               TEST_PREFIX=str(tmp), TEST_CALLED=str(called))

    for group in ("AKMP", "Lipschitz", "Structure"):
        config = f"Comparator/{group}/comparator.json"
        original = (root / config).read_text(encoding="utf-8")

        def run():
            return subprocess.run([str(root / "scripts/verify-comparator.sh"), group], env=env,
                                  capture_output=True, text=True)

        data = json.loads(original)
        data["definition_names"] = ["BoundaryLayersComparator.Elliptic"]
        with changed(root, {config: json.dumps(data)}):
            result = run()
            assert result.returncode != 0 and not called.exists(), result.stdout + result.stderr
            print(f"PASS {group} wrapper rejects definition hole before Lake")
        result = run()
        assert result.returncode == 42 and called.exists(), result.stdout + result.stderr
        actual = json.loads(called.read_text(encoding="utf-8"))
        expected = json.loads(original)
        del expected["enable_nanoda"]
        expected["external_kernels"] = {"nanoda": [str(bin_dir / "nanoda_bin")],
                                        "con-ron": [str(bin_dir / "con-ron")]}
        assert actual == expected
        called.unlink()
        print(f"PASS {group} wrapper propagates Lake exit 42 and uses validated configuration")


def term_tests():
    good = "compared BoundaryLayers.a\ncompared BoundaryLayers.b\ncompared BoundaryLayers.a.mk\n"
    assert parse_terms("G", {"a", "b"}, good, "", 0) == 2
    print("PASS complete comparison of terms (accepted)")
    for label, args in {
        "different term": ({"a"}, "different BoundaryLayersComparator.a\ncompared BoundaryLayers.a\n", "", 0),
        "missing term": ({"a", "c"}, good, "", 0),
        "no terms": (set(), good, "", 0),
        "unexpected line in the comparison": ({"a"}, good + "warning\n", "", 0),
        "error output of the comparison": ({"a"}, good, "error", 0),
        "failed comparison": ({"a"}, good, "", 1),
    }.items():
        expect_failure(label, lambda: parse_terms("G", *args))


def main():
    # Reuse the pure scans of unchanged text across mutations. Each check still
    # walks the copy, reads its current files, and validates all configurations.
    checks.without_comments = functools.cache(checks.without_comments)
    scan = checks.scan

    @functools.cache
    def cached_scan(name, text, groups):
        scan(name, text, dict(groups))

    checks.scan = lambda name, text, groups: cached_scan(
        name, text, tuple((g, tuple(ns)) for g, ns in groups.items()))
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        root = tmp / "tree"
        shutil.copytree(ROOT, root, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".git"))
        check(root)
        print("PASS unmodified source copy (accepted)")
        source_tests(root)
        axiom_tests(root)
        term_tests()
        dispatch_tests(root, tmp)
        check(root)
        print("PASS restored source copy (accepted)")
    print("test-checks: PASS")


if __name__ == "__main__":
    main()
