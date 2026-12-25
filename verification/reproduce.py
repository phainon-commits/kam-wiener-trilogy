"""Replay selected arithmetic certificates from the distribution. Python 3.10+.
No packages, network, historical manuscripts or output files are needed.
Run with python -B verification/reproduce.py (optionally add --json).
"""
from __future__ import annotations
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from io import StringIO
import csv
import json
import math
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
utc = lambda: datetime.now(timezone.utc).isoformat()

def script(name, *args):
    cmd=[sys.executable,'-I','-B','-X','utf8',str(ROOT/name),*args]
    proc=subprocess.run(cmd,cwd=ROOT,capture_output=True,encoding='utf-8',timeout=300)
    if proc.returncode:
        raise RuntimeError((name,proc.returncode,proc.stderr[-2000:],proc.stdout[-1000:]))
    return proc.stdout

def match(a,b,loc='data'):
    if isinstance(b,dict):
        assert isinstance(a,dict) and a.keys()==b.keys(),loc
        return sum(match(a[k],v,loc+'.'+str(k)) for k,v in b.items())
    if isinstance(b,list):
        assert isinstance(a,list) and len(a)==len(b),loc
        return sum(match(i,j,loc+'[]') for i,j in zip(a,b))
    if isinstance(b,float):
        assert math.isclose(a,b,rel_tol=3e-11,abs_tol=1e-11),(loc,a,b)
    else:
        assert type(a) is type(b) and a==b,(loc,a,b)
    return 1

def imported(n):
    # Call pure functions, not the provenance-writing entry points. The latter
    # need a separate historical project and would overwrite the old report.
    mapping={'II':dict(zones='offsets',finite_endpoint='finite_endpoint',dominant_row='dominant_row',
                projected_band='projected_band',history_error_exponents='error_exponents',
                historical='historical'),
             'III':dict(powers='main_powers',finite_envelope='envelope_checks',cluster='cluster',
                shift_arithmetic='shift_arithmetic',two_mode_filters='two_modes')}
    path=ROOT/n/'reproduction'
    src=path/('verify_sol_'+n.lower()+'.py')
    saved=path/('sol-independent'+('-iii' if n=='III' else '')+'.json')
    ref=json.loads(saved.read_text(encoding='utf-8-sig'))
    assert ref['passed'] and ref['script_sha256']==sha256(src.read_bytes()).hexdigest()
    fns=runpy.run_path(str(src))
    groups={}
    for key,func in mapping[n].items():
        out=json.loads(json.dumps(fns[func](),default=str))
        groups[key]=match(out,ref[key],key)
    return dict(compared_fields=groups,total=sum(groups.values()))

def first():
    out=script('verification/I/check.py')
    for part in ('exact identities 4016','16 printed cubic identities',
                 '48 exact finite envelope splits','loses a factor 64'):
        assert part in out,part
    return out.strip()

def second_residue():
    data=json.loads(script('verification/II/residues.py'))
    ref=json.loads((ROOT/'II/reproduction/sideband-checks.json').read_text(encoding='utf-8-sig'))
    exceptions=[a for a in ref['checks'] if not a['passed']]
    assert len(exceptions)==2 and all(not a['required'] for a in exceptions)
    assert all('p=8' in a['name'] and 'residue zero' in a['name'] for a in exceptions)
    assert all(abs(a['value']-float(data['normalized'][0][0]))<2e-13 for a in exceptions)
    assert data['best_residue']==4 and not data['zero_above_reference'] and data['maximum_above_reference']
    return dict(zero=data['normalized'][0],best=data['normalized'][4],
                average=data['normalized_average'],original_diagnostics_below_threshold=len(exceptions))

def cells():
    out=script('III/reproduction/check_cells.py')
    assert 'ledger rows 256' in out and 'negative controls 18' in out
    assert out.count('3D vertices')==8 and out.count('margin ')==5
    return out.strip()

def history():
    path='III/reproduction/check_history.py'
    plain=script(path)
    full=json.loads(script(path,'--json'))
    assert '58 strict power checks' in plain and len(full['checks'])==58
    assert full['integer_checks']['cells']==5700
    assert full['integer_checks']['cubic_m_divisible_by_3']==1140
    assert full['alternating_characters']['formal_character_tests']==45
    return dict(summary=plain.strip(),structured_output=True)

def constants():
    out=script('III/reproduction/check_constant.py')
    assert '7.2398038333896 < K < 7.2404591096114' in out
    assert '1.0562731440295 < K / phi^4 < 1.0563687475419' in out
    return out.strip()

def transition():
    out=script('III/reproduction/check_transition.py')
    assert 'budget factor and doubled opening coefficient negative controls' in out
    assert '27.4159878' in out and '0.3078575' in out
    csvtext=script('III/reproduction/figure_profile.py')
    table=[list(map(float,r)) for r in list(csv.reader(StringIO(csvtext)))[1:]]
    assert len(table)==54
    comparison={}
    for row in out.splitlines():
        if re.fullmatch(r'\s*\d+\.\d+\s+\d+\.\d+\s+\d+\.\d+\s*',row):
            t,z,c=map(float,row.split())
            if t in (20.,30.,35.,40.):
                target=next(line for line in table if line[0]==t)
                assert max(abs(z-target[1]),abs(c-target[2]))<5e-10
                comparison[str(int(t))]=[z,c]
    assert len(comparison)==4
    text=(ROOT/'III/guide-zh.tex').read_text(encoding='utf-8-sig')
    fig=text.split(r'\openpage{10',1)[1].split(r'\end{picture}',1)[0]
    pairs=re.findall(r'(\d+\.\d{3}) (\d+\.\d{3}) [ml]\b',fig)
    assert len(pairs)==108 and pairs[:54]==pairs[54:]
    devs=[]
    for (x,y),(t,z,c,v) in zip(pairs[:54],table,strict=True):
        devs.append(max(abs(float(x)-31-18*(t-20)),abs(float(y)-25-20*v)))
    assert max(devs)<0.000501
    return dict(summary=out.strip(),cross_check=comparison,coordinates=54,max_error_bp=max(devs))

def main():
    if sys.version_info<(3,10) or not __debug__:
        raise SystemExit('Requires Python 3.10 or newer, without -O.')
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--json',action='store_true')
    args=parser.parse_args()
    start=perf_counter()
    report=dict(start_utc=utc(),python=platform.python_version(),tests=[])
    work=[('I / coefficients, envelopes and radius',first),
          ('II / six arithmetic comparisons',lambda:imported('II')),
          ('II / fixed residue diagnostic',second_residue),
          ('III / five independent arithmetic comparisons',lambda:imported('III')),
          ('III / exponent table and discrete Poisson test',cells),
          ('III / history and alternating phases',history),
          ('III / rational enclosure of K',constants),
          ('III / transition and figure coordinates',transition)]
    for name,fn in work:
        t0=perf_counter()
        row=dict(name=name,start_utc=utc())
        try:
            row.update(result=fn(),passed=True)
        except Exception as e:
            row.update(passed=False,error=repr(e))
        row.update(end_utc=utc(),seconds=round(perf_counter()-t0,4))
        report['tests'].append(row)
        if not args.json:
            print('PASS' if row['passed'] else 'FAIL',name,row.get('error',''),flush=True)
    report.update(end_utc=utc(),seconds=round(perf_counter()-start,4),passed=all(r['passed'] for r in report['tests']))
    if args.json:
        print(json.dumps(report,indent=2,ensure_ascii=False))
    else:
        print(f"Passed {sum(r['passed'] for r in report['tests'])}/{len(work)} check groups.")
        print('Two original optional p=8 diagnostics remain below 0.05. See verification/II.')
        print('Finite arithmetic only. These checks do not verify the general analytic proofs.')
    return 0 if report['passed'] else 1

if __name__=='__main__':
    raise SystemExit(main())
