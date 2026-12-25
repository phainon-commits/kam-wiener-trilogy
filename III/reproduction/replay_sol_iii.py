"""Run reviewed historical Paper III checks in a fresh E: directory."""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import mkdtemp
from time import perf_counter

OUTPUT = Path(__file__).resolve().parent
PAPERS = OUTPUT.parents[1]
SOURCE = PAPERS.parent / "work" / "joint-fourier-recovery" / "paired-mode-followup"
FIXED = sorted((SOURCE/"fixed-radius").glob("*.tex"))
RELATIVE = (
    "verify_paper.py","verify_fixed.py","verify_fixed_paper.py",
    "certify_leading.py","verify_cluster.py","verify_cluster_dual.py",
    "verify_first_gap.py","verify_two_inputs.py",
    "certify_cluster_refined_1225.py","verify_extremal_gaps_1225.py",
    "verify_repeat_cell.py","verify_repeat_range.py","verify_cubic_lock.py",
    "verify_envelope_gap.py","verify_cubic_force.py","verify_integer_cubic.py",
    "check_mixed_modes.py","full/cluster-bounds.tex","full/leading-constant.tex",
    "full/ancestor.tex","复审-极值包围-1225.md","探索-极值唯一性-1225.md",
)
RUNS = (
    ("verify_fixed", []),
    ("verify_fixed_paper", ["--output","fixed-paper-checks.json"]),
    ("verify_fixed_paper", ["--self-test","--output","fixed-static-self-checks.json"]),
    ("certify_leading", ["--write"]),
    ("certify_cluster_refined_1225", []),
    ("verify_extremal_gaps_1225", []),
    ("check_mixed_modes", []),
    ("verify_repeat_cell", ["--write"]),
    ("verify_repeat_range", ["--write"]),
    ("verify_cubic_force", ["--write"]),
)


def main():
    clock=perf_counter()
    begin=datetime.now(timezone.utc)
    assert PAPERS.drive.upper()=="E:" and OUTPUT.is_relative_to(PAPERS)
    work=Path(mkdtemp(prefix="paper-III-replay-",dir=PAPERS/"_tmp"))
    before={}
    for path in [*FIXED,*(SOURCE/name for name in RELATIVE)]:
        name=path.relative_to(SOURCE).as_posix()
        target=work/name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,target)
        original=sha256(path.read_bytes()).hexdigest()
        assert sha256(target.read_bytes()).hexdigest()==original
        before[name]=original
    env=os.environ.copy()
    env.update(TEMP=str(work),TMP=str(work),TMPDIR=str(work),PYTHONDONTWRITEBYTECODE="1")
    cases=[]
    for stem,args in RUNS:
        log=OUTPUT/(stem+("-selftest" if "--self-test" in args else "")+".log")
        started=datetime.now(timezone.utc)
        local=perf_counter()
        cmd=[sys.executable,"-B",stem+".py",*args]
        with log.open("ab") as stream:
            stream.write(f"\nUTC start {started.isoformat()}\n".encode())
            stream.flush()
            proc=subprocess.run(cmd,cwd=work,stdout=stream,stderr=subprocess.STDOUT,env=env)
        ended=datetime.now(timezone.utc)
        cases.append(dict(script=stem,arguments=args,exit_code=proc.returncode,
                          start_utc=started.isoformat(),end_utc=ended.isoformat(),
                          elapsed_seconds=perf_counter()-local,log=log.name))
        print(stem,proc.returncode,flush=True)
    for path in work.glob("*.json"):
        shutil.copyfile(path,OUTPUT/path.name)
    for name,hash0 in before.items():
        assert sha256((SOURCE/name).read_bytes()).hexdigest()==hash0
    report=dict(start_utc=begin.isoformat(),end_utc=datetime.now(timezone.utc).isoformat(),
                elapsed_seconds=perf_counter()-clock,source_hashes=before,
                stage=str(work),cases=cases,failed=sum(bool(x["exit_code"]) for x in cases))
    (OUTPUT/"historical-replay.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",
                                                 encoding="utf-8")
    return int(bool(report["failed"]))


if __name__=="__main__":
    raise SystemExit(main())

