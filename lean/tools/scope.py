"""Index the published TeX and check the corresponding Lean theorem names."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
ROOTS = {"I": "response", "II": "recovery", "III": "resonances"}
STATEMENT = re.compile(
    r"\\begin\{(theorem|corollary|lemma|proposition)\}"
    r"(?:\[[^\]]*\])?\s*(?:\\label\{([^}]+)\})?")
LEAN_NAME = re.compile(r"KAM\.(?:I|II|III)\.(?:[\w']+\.)*[\w']+")
STAGES = ("open", "partial", "proved")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def extract(path, paper, filename):
    folder = path / paper / "modular"
    if not folder.is_dir():
        folder = path / paper
    src = folder / (filename + ".tex")
    s = src.read_text(encoding="utf-8-sig")
    return s, f"../{paper}/modular/{src.name}"


def inventory(path):
    entries = {}
    chapters = []
    digest = hashlib.sha256()
    for paper, root in ROOTS.items():
        text, _ = extract(path, paper, root)
        inputs = re.findall(r"\\input\{([a-zA-Z0-9-]+)\}", text)
        require("introduction" in inputs, f"Empty TeX root {paper}")
        for src in inputs:
            if src == "references":
                continue
            s, link = extract(path, paper, src)
            digest.update((link + "\n" + s.rstrip() + "\n").encode("utf8"))
            body = re.sub(r"(?m)(?<!\\)%[^\n]*", "", s)
            statements = list(STATEMENT.finditer(body))
            for i, m in enumerate(statements):
                code = paper + "/" + (m[2] or f"{src}-{i+1}")
                line = 1 + body.count("\n", 0, m.start())
                require(code not in entries, "Duplicate TeX label " + code)
                entries[code] = (m[1], link + f"#L{line}")
            parts = []
            for m in re.finditer(r"\\(sub)*section\*?\{", body):
                line = 1 + body.count("\n", 0, m.start())
                parts.append(f"[{line}]({link}#L{line})")
            eqs = re.findall(r"\\label\{(?:eq|e):[^}]+\}", body)
            chapters.append((paper, src, link, parts, len(statements), len(eqs)))
    return entries, chapters, digest.hexdigest()


def generate(path, annotations):
    items, chapters, digest = inventory(path)
    require(set(items) == set(annotations),
            "Unmapped or obsolete labels " + str(sorted(set(items) ^ set(annotations))))
    names = set()
    counts = {p: {s: 0 for s in STAGES} for p in ROOTS}
    tables = {p: [] for p in ROOTS}
    for code, (kind, link) in items.items():
        row = annotations[code]
        state, title, refs, note = row
        require(state in STAGES and title and note and "|" not in note, code)
        require((state == "open") == (not refs), "Unexpected references for " + code)
        require(all(LEAN_NAME.fullmatch(n) for n in refs), "Invalid Lean names for " + code)
        names.update(refs)
        paper, key = code.split("/", 1)
        counts[paper][state] += 1
        evidence = "<br>".join(f"&#96;{n}&#96;" for n in refs) or "—"
        tables[paper].append(
            f"| [{kind.capitalize()} {key}]({link}) · {title} | {state} | {evidence} | {note} |")
    body = [
        "# Lean coverage of the KAM Wiener trilogy", "",
        "Generated from the English TeX inputs and the reviewed correspondence file.",
        "The index includes every theorem, proposition, lemma and corollary environment,",
        "including the unlabelled proposition. A separate source index lists sections",
        "with arguments outside these environments. Remarks are included there.", "",
        "A **partial** row names proved steps, possibly conditional. An **open** row",
        "has no mapped proof yet. A **proved** row requires a matching statement with",
        "all requested hypotheses discharged. The machine check confirms that the",
        "references exist as kernel theorems. Equivalence with the paper requires review.", "",
        "| Paper | Proved | Partial | Open | Total |", "|---|---:|---:|---:|---:|"]
    for p, c in counts.items():
        body.append(f"| {p} | {c['proved']} | {c['partial']} | {c['open']} | {sum(c.values())} |")
    for paper, rows in tables.items():
        body.extend(["", f"## Paper {paper}", "",
                     "| Statement | Status | Checked declaration names | Scope and remaining work |",
                     "|---|---|---|---|", *rows])
    body.extend(["", "## Source index", "",
                 "Links in the third column point to section and subsection headings.",
                 "Equation counts include explicitly labelled equations.", "",
                 "| Paper | Source | Section lines | Statements | Labelled equations |",
                 "|---|---|---|---:|---:|"])
    for p, src, link, parts, number, eqs in chapters:
        body.append(f"| {p} | [{src}]({link}) | {' · '.join(parts)} | {number} | {eqs} |")
    body.extend(["", f"Normalized SHA-256 of the listed source modules is \x60{digest}\x60.", ""])
    return "\n".join(body), sorted(names), counts


def check_names(names):
    require(bool(names), "Empty reference set")
    lean = ["import KAM", "import Lean", "open Lean Elab Command"]
    # Keep the generated syntax and the elaboration budget bounded per command.
    for i in range(0, len(names), 24):
        batch = ", ".join("\x60" + n for n in names[i:i+24])
        lean.extend(["run_cmd do", "  let env ← getEnv",
                     f"  let declarations : Array Name := #[{batch}]",
                     "  for n in declarations do",
                     "    unless (env.find? n).any (fun c => c.isTheorem) do",
                     '      throwError "Missing theorem {n}"'])
    run = subprocess.run(["lean", "-s262144", "-DwarningAsError=true", "--stdin"], cwd=BASE,
                         input="\n".join(lean) + "\n", capture_output=True, encoding="utf8")
    require(run.returncode == 0, (run.stdout + run.stderr)[-6000:])
    print(f"PASS {len(names)} distinct paper references resolve to Lean theorems")


def describe_declarations(names):
    """Read types from the environment, including implicit section parameters."""
    require(bool(names), "Empty reference set")
    lean = ["import KAM", "import Lean", "import Lean.Util.CollectAxioms",
            "open Lean Elab Command"]
    for i in range(0, len(names), 8):
        batch = ", ".join("\x60" + n for n in names[i:i+8])
        lean.extend(["run_cmd do", "  let env ← getEnv",
                     f"  let declarations : Array Name := #[{batch}]",
                     "  for n in declarations do",
                     '    let some c := env.find? n | throwError "Missing declaration {n}"',
                     '    let some i := env.getModuleIdxFor? n | throwError "No module for {n}"',
                     '    let owner := env.header.moduleNames[i.toNat]!',
                     '    let deps ← collectAxioms n',
                     '    let ty ← liftTermElabM do',
                     '      let fmt ← Lean.Meta.ppExpr c.type',
                     '      pure (toString fmt)',
                     '    let axiomsUsed := String.intercalate "," (deps.toList.map (fun a => a.toString))',
                     '    let row := #[n.toString, owner.toString, axiomsUsed, ty]',
                     '    IO.println ("PAPER_TYPE " ++ (toJson row).compress)'])
    return "\n".join(lean) + "\n"


def validate_descriptions(names, rows):
    seen = set()
    for line in rows:
        if not line.startswith("PAPER_TYPE "):
            continue
        n, owner, deps, ty = json.loads(line.removeprefix("PAPER_TYPE "))
        require(n not in seen and owner.startswith("KAM.") and ty.strip(), n)
        seen.add(n)
        require(not deps or set(deps.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, n)
        print(line)
    require(seen == set(names), "Declaration details mismatch")
    print(f"PASS {len(names)} compiled theorem descriptions")


def show_types(names):
    src = describe_declarations(names)
    run = subprocess.run(["lean", "-s262144", "-DwarningAsError=true", "--stdin"], cwd=BASE,
                         input=src, capture_output=True, encoding="utf8")
    require(run.returncode == 0, (run.stdout + run.stderr)[-6000:])
    validate_descriptions(names, run.stdout.splitlines())


def supplement_names(data):
    """Check the paired-jump labels and their main conclusions separately from the trilogy."""
    required = {
        "full": ("theorem_full", "theorem_full_equivalents", "physical_ratio_certified",
                 "dominant_delay_bounds", "dominant_delay_physical"),
        "bands": ("theorem_bands", "theorem_bands_single", "theorem_initial_multiples",
                  "table_limits", "prescribed_single"),
        "few": ("theorem_few", "variational_chain", "Zsharp_attained", "Zsharp_strictMono",
                "Zsharp_tendsto_K", "Zsharp_one_eq_Zd_one", "Zsharp_uses_budget",
                "eventual_strict_gain"),
        "logclaim": ("corollary_logclaim", "original_logarithmic_threshold",
                     "original_logarithmic_obstruction", "original_log_transition",
                     "original_growing_limits", "masked_rotation_exists"),
        "extractlemma": ("extractlemma", "band_physical_coefficient", "band_physical_zero_degree"),
        "jetlemma": ("jetlemma", "pair_increment_ready", "jetScale_global"),
    }
    group = data["declarations"]
    require(set(group) == set(required), "Incomplete or unexpected supplement label")
    require(re.fullmatch("[a-f0-9]{64}", data["manuscript_sha256"]), "Manuscript hash")
    names = set()
    for key, conclusions in required.items():
        refs = group[key]
        require(refs and refs[0] == "KAM.Supplement." + conclusions[0], key)
        require(len(refs) == len(set(refs)), "Duplicate reference in " + key)
        require(all("KAM.Supplement." + n in refs for n in conclusions),
                "Missing supplementary conclusion in " + key)
        for n in refs:
            require(re.fullmatch(r"KAM\.(?:Supplement|III)\.(?:[\w']+\.)*[\w']+", n), n)
            names.add(n)
    return sorted(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--papers", type=Path, default=BASE.parent)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    annotation = json.loads((BASE / "proofmap/status.json").read_text(encoding="utf8"))
    report, names, counts = generate(args.papers, annotation)
    path = BASE / "COVERAGE.md"
    if args.write:
        path.write_text(report, encoding="utf8", newline="\n")
    else:
        require(report == path.read_text(encoding="utf8"), "Stale COVERAGE.md")
    print(json.dumps(counts))
    supplement = supplement_names(json.loads(
        (BASE / "proofmap/supplement.json").read_text(encoding="utf8")))
    print(f"Supplement: six statement labels and {len(supplement)} theorem references")
    names = sorted(set(names).union(supplement))
    if args.lean or args.complete:
        check_names(names)
    if args.complete:
        show_types(names)
    if args.complete and any(c["partial"] or c["open"] for c in counts.values()):
        sys.exit("Incomplete formalization. See COVERAGE.md.")


if __name__ == "__main__":
    main()
