"""Validate the proof inventory and run the transitive axiom audit."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^import\s+([\w.]+)\s*$", re.MULTILINE)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|axioms|unsafe|native_decide|sorryAx|ofReduceBool|"
    r"run_cmd|run_tac|elab_rules|macro_rules|implemented_by)\b|"
    r"#(?:eval|print|check|reduce)|set_option\s+(?:debug\.skipKernelTC|warningAsError)"
)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def inventory(root=BASE):
    files = {p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
             for p in sorted((root / "KAM").rglob("*.lean"))}
    require(files, "No proof files")
    top = (root / "KAM.lean").read_text(encoding="utf8")
    imports = IMPORT.findall(top)
    require(sorted(imports) == sorted(files), "KAM.lean must import every proof file once")
    require(all(IMPORT.fullmatch(line) for line in top.splitlines() if line.strip()),
            "Only imports belong in KAM.lean")
    libs = set()
    for module, file in files.items():
        src = file.read_text(encoding="utf8")
        match = FORBIDDEN.search(src)
        require(not match, f"Unsupported token in {module} {match}")
        require(not re.search(r"^\s*(?:public |private |meta )+import ", src, re.MULTILINE),
                f"Use explicit module imports in {module}")
        for lib in IMPORT.findall(src):
            if lib.startswith("Mathlib."):
                libs.add(lib)
            else:
                require(lib in files, f"Undeclared dependency {lib} in {module}")
    require(libs, "No Mathlib imports")
    return set(files) | {"KAM"}, sorted(libs)


def lean(args, *, cwd=BASE, env=None, success=True):
    result = subprocess.run(["lean", *args], cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    require((result.returncode == 0) == success,
            f"Unexpected Lean exit {result.returncode}\n{result.stdout[-5000:]}")
    return result.stdout


def negative_tests(root=BASE):
    with tempfile.TemporaryDirectory(dir=root) as folder:
        tmp = Path(folder)
        (tmp / "KAM").mkdir()
        (tmp / "KAM.lean").write_text("import KAM.Bad\n", encoding="utf8")
        test = tmp / "KAM/Bad.lean"
        test.write_text("axiom injected : False\ntheorem bad : False := injected\n",
                        encoding="utf8")
        try:
            inventory(tmp)
        except RuntimeError as exc:
            require("Unsupported token" in str(exc), str(exc))
        else:
            raise RuntimeError("Extra axiom passed the source check")
        lean(["-o", "KAM/Bad.olean", "KAM/Bad.lean"], cwd=tmp)
        checker = (root / "tools/Audit.lean").read_text(encoding="utf8")
        (tmp / "Reject.lean").write_text(
            checker.replace("import KAM\n", "import KAM.Bad\n"), encoding="utf8")
        env = dict(os.environ)
        env["LEAN_PATH"] = str(tmp) + os.pathsep + env.get("LEAN_PATH", "")
        msg = lean(["Reject.lean"], cwd=tmp, env=env, success=False)
        require("Disallowed dependency" in msg or "New axiom" in msg, msg)
        test.write_text("theorem invalid : 0 = 1 := by rfl\n", encoding="utf8")
        require("rfl" in lean(["KAM/Bad.lean"], cwd=tmp, success=False),
                "Invalid proof was not rejected as expected")
        print("PASS negative controls (source, imported axiom, invalid proof)")


def audit(root=BASE):
    modules, _ = inventory(root)
    output = lean(["-s262144", "-DwarningAsError=true", "tools/Audit.lean"], cwd=root)
    print(output, end="")
    checked = set(re.findall(r"^AUDITED (\S+) [0-9]+", output, re.MULTILINE))
    require(checked == modules, f"Audit module mismatch {modules ^ checked}")
    require(re.search("^PASS ", output, re.MULTILINE), "Missing audit result")


def replay_inventory(modules, lines):
    """Check the verbose output of the pinned LeanChecker in a pipefail pipeline."""
    seen = set()
    for line in lines:
        print(line, end="", flush=True)
        match = re.fullmatch(r"replaying (\S+)", line.strip())
        if match:
            module = match[1]
            require(module not in seen, f"Repeated replay of {module}")
            seen.add(module)
    require(seen == modules, f"Replay module mismatch {sorted(modules ^ seen)}")
    print(f"PASS replay inventory includes all {len(modules)} modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("inventory", "dependencies", "audit", "test", "replay"))
    cmd = parser.parse_args().command
    modules, libs = inventory()
    if cmd == "dependencies":
        print(" ".join(libs))
    elif cmd == "inventory":
        print(json.dumps({"modules": sorted(modules), "mathlib": libs}, indent=2))
    elif cmd == "test":
        negative_tests()
    elif cmd == "replay":
        replay_inventory(modules, sys.stdin)
    else:
        audit()


if __name__ == "__main__":
    main()
