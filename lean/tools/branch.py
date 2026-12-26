"""Review branch only. The independent Lake job is authoritative."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import check
import scope

ROOT = Path(__file__).resolve().parents[1]


def names():
    rows = json.loads((ROOT / "proofmap/status.json").read_text(encoding="utf8"))
    review = json.loads((ROOT / "proofmap/candidates.json").read_text(encoding="utf8"))
    report, public, _ = scope.generate(ROOT.parent, rows)
    scope.require(report == (ROOT / "COVERAGE.md").read_text(encoding="utf8"), "Stale report")
    scope.require(set(review) == {k for k, v in rows.items() if v[0] != "proved"},
                  "Each remaining row needs proposed declarations")
    refs = set(public)
    for k, ns in review.items():
        scope.require(ns and all(scope.LEAN_NAME.fullmatch(n) for n in ns), k)
        refs.update(ns)
    scope.check_names(sorted(refs))
    print(f"Review includes {len(rows)} paper statements, {len(review)} awaiting correspondence review")


def grouped(run):
    modules, libs = check.inventory()
    visited = set()
    order = []

    def visit(m):
        if m in visited:
            return
        visited.add(m)
        path = ROOT / (m.replace(".", "/") + ".lean")
        s = path.read_text(encoding="utf8")
        for dep in check.IMPORT.findall(s):
            if dep in modules:
                visit(dep)
        # Keep line numbers for diagnostics. No object files are produced.
        body = "\n".join("" if check.IMPORT.fullmatch(line) else line for line in s.splitlines())
        order.append([m, body])

    for m in ["KAM.III.PaperCentral", "KAM.III.PaperCubic", "KAM.III.PaperCluster", "KAM"]:
        visit(m)
    scope.require(visited == modules and len(order) == len(modules), "Inventory mismatch")
    print(f"Grouped diagnostics for {len(order)} files", flush=True)
    if not run:
        return
    with TemporaryDirectory(dir=ROOT, prefix="diagnostics-") as folder:
        target = Path(folder)
        sources = target / "inputs.json"
        sources.write_text(json.dumps(order, ensure_ascii=False), encoding="utf8")
        header = ["module", "public meta import Lean.Elab.Frontend"]
        header.extend("public import " + m for m in libs)
        text = (ROOT / "tools/GroupCheck.txt").read_text(encoding="utf8")
        main = target / "GroupCheck.lean"
        main.write_text("\n".join(header) + "\n" + text.replace("INPUT_FILE", sources.as_posix()),
                        encoding="utf8")
        subprocess.run(["lean", "-j1", "-s262144", "--root=" + str(target), str(main)],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["names", "plan", "diagnostics"])
    cmd = parser.parse_args().mode
    if cmd == "names":
        names()
    else:
        grouped(cmd == "diagnostics")
