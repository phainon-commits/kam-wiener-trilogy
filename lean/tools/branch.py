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
    scope.show_types(sorted(refs))
    print(f"Review includes {len(rows)} paper statements, {len(review)} awaiting correspondence review")


def partition(order, graph, cached):
    # Use only a downward-closed prefix. Validate that prefix with Lake before
    # loading any restored objects. Source edits or changed imports can rebuild it.
    prefix = set()
    for name, _ in order:
        if name != "KAM" and name in cached and graph[name] <= prefix:
            prefix.add(name)
    roots = set(prefix)
    for m in prefix:
        roots.difference_update(graph[m])
    pending = [(n, s) for n, s in order if n not in prefix]
    return prefix, sorted(roots), pending


def diagnostic_pass(target, libs, roots, pending, count):
    sources = target / "inputs.json"
    sources.write_text(json.dumps(pending, ensure_ascii=False), encoding="utf8")
    main = target / "GroupCheck.lean"
    text = (ROOT / "tools/GroupCheck.txt").read_text(encoding="utf8")
    if roots:
        header = ["import Lean.Elab.Frontend"] + ["import " + m for m in libs + roots]
        # Ordinary Lean files use the legacy import model. Keep a blank line
        # instead of the public section so source positions stay identical.
        text = text.replace("@[expose] public section", "")
    else:
        header = ["module", "public meta import Lean.Elab.Frontend"]
        header.extend("public import " + m for m in libs)
    main.write_text("\n".join(header) + "\n" + text.replace("INPUT_FILE", sources.as_posix()),
                    encoding="utf8")
    print(f"Diagnostic split: {count} Lake modules and {len(pending)} source files", flush=True)
    result = subprocess.run(["lean", "-j1", "-s262144", "--root=" + str(target), str(main)],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    if roots and "Grouped diagnostics found errors in " not in result.stdout:
        print("The imported frontend did not finish. Rechecking all sources.", flush=True)
        return False
    result.check_returncode()
    scope.require(f"Grouped diagnostics found errors in 0 of {len(pending)} files" in result.stdout,
                  "Missing frontend result")
    return True


def grouped(run):
    modules, libs = check.inventory()
    visited = set()
    order = []
    graph = {}

    def visit(m):
        if m in visited:
            return
        visited.add(m)
        path = ROOT / (m.replace(".", "/") + ".lean")
        s = path.read_text(encoding="utf8")
        graph[m] = set()
        for dep in check.IMPORT.findall(s):
            if dep in modules:
                graph[m].add(dep)
                visit(dep)
        # Keep line numbers for diagnostics. The frontend emits no object files.
        body = "\n".join("" if check.IMPORT.fullmatch(line) else line for line in s.splitlines())
        if m == "KAM":
            # The root has only imports. Its entire dependency set precedes
            # this final probe. A blank input has no command for the frontend.
            scope.require(not body.strip(), "Unexpected root declaration")
            body = "namespace KAM\nend KAM\n"
        order.append([m, body])

    for m in ["KAM.III.PaperCentral", "KAM.III.PaperCubic", "KAM.III.PaperCluster", "KAM"]:
        visit(m)
    scope.require(visited == modules and len(order) == len(modules), "Inventory mismatch")
    print(f"Grouped diagnostics for {len(order)} files", flush=True)
    built = ROOT / ".lake/build/lib/lean"
    cached = {m for m in visited if (built / (m.replace(".", "/") + ".olean")).is_file()}
    prefix, roots, pending = partition(order, graph, cached)
    scope.require(len(pending) + len(prefix) == len(order), "Incomplete partition")
    scope.require(not any(graph[m] - prefix for m in prefix), "Incomplete dependency set")
    if not run:
        return
    with TemporaryDirectory(dir=ROOT, prefix="diagnostics-") as folder:
        target = Path(folder)
        if roots and subprocess.run(["lake", "build", *roots], cwd=ROOT).returncode == 0:
            if diagnostic_pass(target, libs, roots, pending, len(prefix)):
                return
        diagnostic_pass(target, libs, [], order, 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["names", "plan", "diagnostics"])
    cmd = parser.parse_args().mode
    if cmd == "names":
        names()
    else:
        grouped(cmd == "diagnostics")
