"""Shared inputs and source checks for the verification scripts."""
import json
import os
import re
from pathlib import Path

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
NAME = rf"{IDENT}(?:\.{IDENT})*"
UNICODE_IDENT = r"[^\W\d][\w']*"
UNICODE_NAME = rf"{UNICODE_IDENT}(?:\.{UNICODE_IDENT})*"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    def unique(pairs):
        data = dict(pairs)
        require(len(data) == len(pairs), f"{path.name}: duplicate JSON key")
        return data

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def manifest(root):
    path = root / "scripts/theorems.json"
    require(not path.is_symlink() and not path.parent.is_symlink(), "symbolic link to theorem manifest")
    data = read_json(path)
    require(isinstance(data, dict) and data, "empty or invalid theorem manifest")
    for group, names in data.items():
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", group) and isinstance(names, list) and names,
                f"invalid manifest group {group}")
        require(all(isinstance(n, str) and re.fullmatch(NAME, n) and n.endswith(".proof")
                    for n in names), f"{group}: invalid theorem name")
    names = [n for group in data.values() for n in group]
    require(len(names) == len(set(names)), "duplicate theorem name in manifest")
    return data


# Preserve strings and quoted identifiers, even when they contain comment markers.
# The scan below permits only the string literals used by the library.
TOKEN = re.compile(r'/-|--|«[^»]*»|r(#+)"|"(?:\\.|[^"\\])*"', re.S)
BLOCK = re.compile(r"/-|-/")


def without_comments(text):
    out, i = [], 0
    while match := TOKEN.search(text, i):
        out.append(text[i:match.start()])
        token = match[0]
        i = match.end()
        # Lean reads `/--/`, `/-/-/` and `//-` differently from this scan. Reject them.
        if token in ("--", "/-"):
            require((match.start() == 0 or text[match.start() - 1].isspace())
                    and not text.startswith(("/-/", "/--/"), match.start()), "unexpected comment syntax")
        if token == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append(" ")
        elif token == "/-":
            depth = 1
            while depth:
                end = BLOCK.search(text, i)
                require(end is not None, "unterminated block comment")
                depth += 1 if end[0] == "/-" else -1
                i = end.end()
            out.append(" " + "\n" * text.count("\n", match.start(), i))
        elif match[1]:
            end = text.find('"' + match[1], i)
            require(end >= 0, "unterminated raw string")
            i = end + 1 + len(match[1])
            out.append(text[match.start():i])
        else:
            # Interpolations contain Lean expressions, including nested strings.
            # None are used here, so reject them before interpreting their contents.
            require(not (token.startswith('"') and match.start() > 0
                         and text[match.start() - 1] == "!"), "unexpected interpolated string")
            out.append(token)
    return "".join(out) + text[i:]


FORBIDDEN = re.compile(
    r"(?<![\w'])(?:sorry|sorryAx|admit|stop|axiom|constant|native_decide|"
    r"ofReduceBool|ofReduceNat|maxHeartbeats|implemented_by|unsafe|opaque|partial|"
    r"extern|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|"
    r"initialize|builtin_initialize|run_cmd|run_tac|run_elab|run_meta|by_elab|register_option|"
    r"register_builtin_option|attribute|export|alias|renaming|Lean|Lake|Meta|Elab|Parser|IO|"
    r"MetaM|TermElabM|TacticM|CommandElabM|unsafeCast|command_elab|term_elab|tactic_elab|"
    r"builtin_command_elab|builtin_term_elab|builtin_tactic|skipKernelTC|maxRecDepth|eval%|elab%|"
    r"include_str|include_bytes|notation|infix|infixl|infixr|prefix|postfix)"
    r"(?![\w'])|#\s*[A-Za-z_][\w]*"
)
OPTION = "set_option backward.isDefEq.respectTransparency false in"
OPEN_WORD = re.compile(r"(?<![\w'])open(?![\w'])")
OPEN_COMMAND = re.compile(r"(?m)^(?P<indent>[ \t]*)open[^\n]*(?:\n(?P=indent)[ \t]+[^\n]*)*")
OPEN_DECL = re.compile(rf"open (?:scoped )?{NAME}(?: {NAME})*|open {NAME} \({NAME}(?: {NAME})*\)")
LOCAL_OPENS = {"open " + n + " in" for n in
               ("AffineMap", "Classical", "FirstOrderRate", "HigherRateAux", "Microscopic",
                "NeumannComparison", "VariationalJets", "scoped Pointwise")}
NOTATIONS = {
    'local notation "Freq" d => (Fin d → ℤ)',
    'local notation "X" => Point d × ℝ',
    'local notation "depthMeasure" => volume.restrict (Ioi (0 : ℝ))',
    'local notation "adj" => (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F))',
}

# The kernel and the comparator check what a proof file proves, whatever its names and notations stand for. So a proof
# file may open any namespace locally and abbreviate any term. The scan then covers the term.
PROOFS = "BoundaryLayers/Proofs/"
LOCAL_OPEN = re.compile(rf"open (?:scoped )?{NAME}(?: {NAME})* in(?: .*)?")
LOCAL_NOTATION = re.compile(r"""(?m)^local notation(?: (?:"[\w'(), ]+"|\w+))+ => """)

# The Lake file is executable Lean. Permit this package declaration and its two
# library targets, with the Mathlib revision allowed to change.
LAKEFILE = """
import Lake
open Lake DSL
package «BoundaryLayers» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "REVISION"
@[default_target]
lean_lib «BoundaryLayers» where
  globs := #[.andSubmodules `BoundaryLayers]
lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
"""


def lines(text):
    """Keep code lines and indentation, ignoring blank lines and trailing space."""
    return "\n".join(line.rstrip() for line in text.splitlines() if line.strip())


def check_opens(name, text):
    text = lines(text)
    for word in OPEN_WORD.finditer(text):
        start = text.rfind("\n", 0, word.start()) + 1
        require(not text[start:word.start()].strip(), f"{name}: unexpected open syntax")
        command = OPEN_COMMAND.match(text, start)
        first = command[0].splitlines()[0].strip()
        if first in LOCAL_OPENS or name.startswith(PROOFS) and LOCAL_OPEN.fullmatch(first):
            continue
        decl = " ".join(command[0].split())
        require(OPEN_DECL.fullmatch(decl) and not {"in", "hiding", "renaming"} & set(decl.split())
                and not re.match(r"\n[ \t]*in\b", text[command.end():]),
                f"{name}: unexpected open declaration")



def scan(name, text, groups):
    if name == "lakefile.lean":
        config, revisions = re.subn(r'(?<= @ ")[0-9a-f]{40}(?=")', "REVISION", lines(text))
        require(revisions == 1 and config == lines(LAKEFILE), "lakefile.lean: unexpected package configuration")
        return

    # Do not let comment markers inside quoted identifiers conceal code.
    require(all(re.fullmatch(NAME, n) for n in re.findall(r"«([^»]*)»", text)),
            f"{name}: unexpected quoted identifier")
    text = text.replace("«", "").replace("»", "")
    # Only these complete lines may introduce notation or change options.
    checked = "\n".join(line for line in text.splitlines()
                        if line.strip() not in NOTATIONS | {OPTION})
    if name.startswith(PROOFS):
        checked = LOCAL_NOTATION.sub("", checked)
    require('"' not in checked, f"{name}: unexpected string literal")
    require(not re.search(r"(?<![\w'])set_option(?![\w'])", checked),
            f"{name}: unexpected set_option")
    check_opens(name, checked)
    hits = FORBIDDEN.findall(checked)
    match = re.fullmatch(rf"Comparator/({IDENT})/Challenge\.lean", name)
    allowed = ["sorry"] * len(groups[match[1]]) if match else []
    require(hits == allowed, f"{name}: forbidden constructs {hits}; expected {allowed}")

    # All imports in this tree occupy one line each in the module header.
    imports, _ = header(text)
    for module in imports:
        require(module == "Mathlib" or module.startswith(("Mathlib.", "BoundaryLayers."))
                or module == "BoundaryLayers"
                or (match is None and re.fullmatch(rf"Comparator/({IDENT})/Solution\.lean", name)
                    and module == name.removesuffix("/Solution.lean").replace("/", ".") + ".SolutionBasic"),
                f"{name}: unexpected import {module}")


IMPORT = re.compile(rf"(?:public )?import (?:all )?({NAME})")


def header(text):
    rows = lines(text).splitlines()
    require(rows and rows[0] == "module", "expected module header")
    i = 1
    imports = []
    while i < len(rows) and (match := IMPORT.fullmatch(rows[i])):
        imports.append(match[1])
        i += 1
    body = "\n".join(rows[i:])
    require(not re.search(r"(?<![\w'])import(?![\w'])", body), "unexpected import syntax")
    return imports, body


def sources(root, groups):
    def walk_error(error):
        raise error

    code = {}
    expected = {"BoundaryLayers.lean", "lakefile.lean"}
    expected |= {f"Comparator/{g}/{f}.lean" for g in groups
                 for f in ("Challenge", "SolutionBasic", "Solution")}
    for folder, dirs, files in os.walk(root, onerror=walk_error):
        if Path(folder) == root:
            dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
            files = [f for f in files if f not in (".lake", ".git")]
        dirs.sort()
        for entry in dirs + sorted(files):
            path = Path(folder) / entry
            require(not path.is_symlink(), f"{path.relative_to(root)}: symbolic link")
            if path.suffix in {".olean", ".ilean"}:
                raise ValueError(f"{path.relative_to(root)}: compiled Lean file")
            if path.name == "lakefile.toml":
                raise ValueError("unexpected lakefile.toml")
            if path.suffix != ".lean":
                continue
            name = path.relative_to(root).as_posix()
            require(path.is_file() and (name in expected or name.startswith("BoundaryLayers/")),
                    f"{name}: unexpected Lean file")
            text = without_comments(path.read_text(encoding="utf-8"))
            scan(name, text, groups)
            code[name] = text
    require(expected <= code.keys(), f"missing Lean files: {sorted(expected - code.keys())}")
    return code


DECL = re.compile(rf"(?m)^(?:def|abbrev|structure) ({NAME})(?=\s|$)")


def items(body):
    """The commands and the declarations of a module, as pairs (name, text). The name of a command is None, and the name
    of a declaration contains the namespaces inside of the module."""
    found, scopes = [], []
    for row in body.splitlines():
        if row[0].isspace():
            require(found, "unexpected indentation")
            found[-1] = (found[-1][0], found[-1][1] + "\n" + row)
        elif match := DECL.match(row):
            found.append((".".join([n for word, n in scopes if word == "namespace"] + [match[1]]), row))
        else:
            word, _, name = row.partition(" ")
            require(word in ("open", "variable", "namespace", "section", "end"), f"unexpected command: {row}")
            if word in ("namespace", "section"):
                require(re.fullmatch(NAME, name), f"unexpected command: {row}")
                scopes.append((word, name))
            elif word == "end":
                require(scopes and scopes.pop()[1] == name, f"unexpected command: {row}")
            found.append((None, row))
    require(not scopes, "missing end")
    return found


def select(module, names):
    """The text of a module without its other declarations, and without the inner namespaces and sections which then
    contain no declaration."""
    kept, scopes = [], []
    for name, text in module:
        if name is not None and name not in names:
            continue
        if name is None and text.startswith(("namespace ", "section ")):
            scopes.append(len(kept))
        kept.append((name, text))
        if name is None and text.startswith("end "):
            start = scopes.pop()
            if all(n is None for n, _ in kept[start:]):
                del kept[start:]
    return "\n".join(text for _, text in kept)


# The comparator files write the proofs of these two bounds for indices as terms. The tactic `omega` leaves an auxiliary
# lemma whose name contains the name of the file, and the comparator compares names.
INDEX_PROOFS = {
    "⟨0, by omega⟩": "⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩",
    "⟨1, by omega⟩": "⟨1, hd⟩",
}


def comparator_form(text):
    for tactic, term in INDEX_PROOFS.items():
        text = text.replace(tactic, term)
    return text


MAIN_DEFS = "BoundaryLayers/Defs/Main/"
MAIN_STATEMENTS = "BoundaryLayers/Statements/Main/"
# The files of Statements/Main which belong to a group, if it is not the single file with the name of the group.
STATEMENTS = {"Structure": ("Structure", "Principal", "Cones", "Points")}
# Groups whose statements also use definitions outside of Defs/Main, with the modules which they may copy from. The other
# modules of these folders are interfaces of the proof and must not enter a statement.
EXTRA_DEFS = {
    group: tuple(f"BoundaryLayers/Defs/{m}.lean" for m in modules) for group, modules in {
        "Expansion": ("Expansion/Domain", "Expansion/Patches", "Expansion/LayerStep", "Expansion/Recursion",
                      "Expansion/Data"),
        "Structure": ("Cell/Torus", "Data/Comparison", "Kink/Scalar", "Lift/Boundary", "Phase/Spectrum",
                      "Regularity/Abstract", "Regularity/Ball", "Regularity/Kernel", "Regularity/Layer",
                      "Regularity/Principal", "Regularity/Spaces", "Regularity/Sphere", "Regularity/Tail",
                      "Trace/Faces"),
    }.items()
}


def statement_files(group):
    return [f"{MAIN_STATEMENTS}{m}.lean" for m in STATEMENTS.get(group, (group,))]


def library_modules(code, extra=()):
    modules = {}
    for name, text in code.items():
        if not (name.startswith((MAIN_DEFS, MAIN_STATEMENTS)) or name in extra):
            continue
        _, body = header(text)
        match = re.fullmatch(rf"@\[expose\] public section\n(.*?)noncomputable section\n"
                             rf"namespace BoundaryLayers(?:\.({NAME}))?\n(.*)\nend BoundaryLayers(?:\.({NAME}))?",
                             body, re.S)
        require(match and match[2] == match[4], f"{name}: unexpected definition module format")
        inner = f"namespace {match[2]}\n{match[3]}\nend {match[2]}" if match[2] else match[3]
        modules[name] = items(match[1] + inner)
    return modules


def needed_definitions(group, names, definitions):
    """Follow the names used by the statements and their definitions, including dotted prefixes (such as a structure
    name in a field projection) and names relative to the namespace of the definition. Field access `x.f` uses a
    definition `S.f` of a structure `S` of the library, and not a definition `f`."""
    members = {}
    for n in definitions:
        structure, dot, member = n.rpartition(".")
        if dot and structure in definitions:
            members.setdefault(member, []).append(n)
    needed = set()
    pending = [n.removesuffix(".proof") + ".Stmt" for n in names]
    while pending:
        n = pending.pop()
        if n in needed:
            continue
        require(n in definitions, f"{group}: missing library declaration {n}")
        needed.add(n)
        scopes = [""] + [n[:dot.end()] for dot in re.finditer(r"\.", n)]
        for match in re.finditer(UNICODE_NAME, definitions[n]):
            parts = match[0].split(".")
            dotted = definitions[n][:match.start()].endswith(".")
            if not dotted:
                pending.extend(p for i in range(1, len(parts) + 1) for scope in scopes
                               if (p := scope + ".".join(parts[:i])) in definitions)
            pending.extend(p for part in parts[0 if dotted else 1:] for p in members.get(part, []))
    return needed


def mathlib_imports(code, modules):
    return sorted({m for name in modules for m in header(code[name])[0]
                   if m == "Mathlib" or m.startswith("Mathlib.")})


def validate_comparators(root, groups, code):
    """Validate every group and return the exact configuration objects to use."""
    folder = root / "Comparator"
    require({p.name for p in folder.iterdir()} == set(groups), "comparator groups differ from manifest")
    # The manifest must cover every main statement.
    main = library_modules(code)
    require({name for name in main if name.startswith(MAIN_STATEMENTS)}
            == {name for group in groups for name in statement_files(group)}, "statement files differ from manifest")
    for group, names in groups.items():
        stated = [n.removesuffix(".Stmt") + ".proof" for file in statement_files(group) for n, _ in main[file]
                  if n is not None and n.endswith(".Stmt")]
        require(sorted(names) == sorted(stated), f"{group}: theorem manifest differs from main statements")
    configs = {}
    for group, names in groups.items():
        base = f"Comparator/{group}/"
        extra = EXTRA_DEFS.get(group, ())
        library = library_modules(code, extra)
        declared = [d for module in library.values() for d in module if d[0] is not None]
        definitions = dict(declared)
        require(len(definitions) == len(declared), "duplicate library definitions")
        needed = needed_definitions(group, names, definitions)
        # All of Defs/Main, and those further modules which supply a definition.
        imports_from_library = mathlib_imports(code, [
            name for name in code if name.startswith(MAIN_DEFS)
            or name in extra and any(n in needed for n, _ in library[name])])
        config = read_json(root / base / "comparator.json")
        require(isinstance(config, dict), f"{group}: invalid comparator configuration")
        expected = {"challenge_module": f"Comparator.{group}.Challenge",
                    "solution_module": f"Comparator.{group}.Solution",
                    "theorem_names": ["BoundaryLayersComparator." + n for n in names],
                    "definition_names": [], "enable_nanoda": True,
                    "permitted_axioms": config.get("permitted_axioms")}
        require(config == expected and config["enable_nanoda"] is True
                and isinstance(config["permitted_axioms"], list)
                and sorted(config["permitted_axioms"]) == sorted(AXIOMS),
                f"{group}: unexpected comparator configuration")
        challenge, basic = (lines(code[base + f + ".lean"]) for f in ("Challenge", "SolutionBasic"))
        for source in (challenge, basic):
            imports, _ = header(source)
            require(imports and all(m == "Mathlib" or m.startswith("Mathlib.") for m in imports),
                    f"{group}: Challenge and SolutionBasic must import only Mathlib")
            require(imports == imports_from_library, f"{group}: imports differ from library definitions")
        end = "\nend BoundaryLayersComparator"
        holes = "\n".join(f"theorem {n} : {n.removesuffix('.proof')}.Stmt := sorry" for n in names)
        require(basic.endswith(end) and challenge == basic.removesuffix(end) + "\n" + holes + end,
                f"{group}: Challenge definitions or theorem declarations differ from SolutionBasic or manifest")
        _, body = header(basic)
        opening = "@[expose] public section\nnoncomputable section\nnamespace BoundaryLayersComparator\n"
        require(body.startswith(opening), f"{group}: unexpected opening")
        blocks = body.removeprefix(opening).removesuffix(end)
        sections = re.findall(r"(?ms)^section\n(.*?)\nend$", blocks)
        require("\n".join("section\n" + s + "\nend" for s in sections) == blocks,
                f"{group}: unexpected code outside definition sections")
        copied = []
        for section in sections:
            # Each section is an ordered selection of one library module's declarations, with the same opens, variables
            # and namespaces. Compare the whole text, including Stmt; only the lines may be broken differently, since
            # comparator_form makes some of them longer.
            selected = [n for n, _ in items(section) if n is not None]
            require(selected and any(section.split() == comparator_form(select(module, selected)).split()
                                     for module in library.values()),
                    f"{group}: definitions or context differ from library")
            copied.extend(selected)
        require(set(copied) == needed, f"{group}: missing or extra copied definitions")
        require(len(copied) == len(set(copied)) and
                {n for n in copied if n.endswith(".Stmt")} == {n.removesuffix(".proof") + ".Stmt" for n in names},
                f"{group}: copied declarations differ from manifest")
        headers = re.findall(r"(?m)^public theorem (.*)$", code[base + "Solution.lean"])
        expected_headers = [f"{n} : {n.removesuffix('.proof')}.Stmt :=" for n in names]
        require(len(headers) == len(expected_headers) and
                all(h == e or h.startswith(e + " ") for h, e in zip(headers, expected_headers)),
                f"{group}: Solution theorem headers differ from manifest")
        configs[group] = config
    return configs
