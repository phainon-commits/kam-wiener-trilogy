"""Verify an extracted edition or the original modular workspace.
This reads files only. Use Python 3.10 or newer. No third-party packages.
"""
from __future__ import annotations
import argparse
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
EDITION = {'I':('v3','response'),'II':('v3','recovery'),'III':('v1','resonances')}
utc = lambda:datetime.now(timezone.utc).isoformat()

def ensure(value, message):
    if not value:
        raise ValueError(message)
def need(rel):
    path=(ROOT/rel).resolve()
    ensure(path.is_relative_to(ROOT) and path.is_file(),f'Bad or absent path {rel}')
    return path
def digest(data):
    return sha256(data).hexdigest()
def record(name):
    return json.loads(need(name).read_text(encoding='utf-8-sig'))
def scan(tex):
    labels=re.findall(r'\\label\{([^}]+)\}',tex)
    refs=re.findall(r'\\(?:eq)?ref\{([^}]+)\}',tex)
    citing=[a.strip() for group in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',tex)
            for a in group.split(',')]
    bib=re.findall(r'\\bibitem\{([^}]+)\}',tex)
    dup=[k for k,n in Counter(labels+bib).items() if n>1]
    ensure(not dup,('duplicate label or key',dup))
    ensure(not (set(refs)-set(labels)),('unknown reference',sorted(set(refs)-set(labels))))
    ensure(set(citing)==set(bib),('unknown or unused source',set(citing)^set(bib)))
    return dict(labels=len(labels),references=len(refs),citations=len(citing),sources=len(bib)),set(bib)

def negative_controls():
    original=r'\label{h}\eqref{h}\cite[p.~3]{a,b}\bibitem{a}\bibitem{b}'
    scan(original)
    mutants=[original+r'\label{h}', original.replace('eqref{h}','eqref{a}'),
             original.replace('a,b','a,c'),original.replace('a,b','b')]
    for sample in mutants:
        try:scan(sample)
        except ValueError:continue
        raise RuntimeError('A bad label/citation control survived.')
    return len(mutants)

def inside(rel):
    return need(rel).read_bytes()
def check_paper(n,version,title,merged):
    tag=f'paper-{n}-{version}'
    mf=record('checkpoints/'+tag+'.json')
    vr=record('checks/'+tag+'.verified.json')
    ensure(n==mf['paper'] and mf['version']==version and vr['passed'],tag)
    ensure(vr['zip_sha256']==mf['zip_sha256'] and vr['members']==mf['verified'],tag)
    ensure(digest(inside('checkpoints/'+tag+'.json'))==vr['manifest_sha256'],tag)
    files=mf['archive_files']
    folder=ROOT/n
    expanded=(folder/'modular').is_dir()
    if expanded:
        for rel,h in files.items():
            ensure(digest(inside(n+'/'+rel))==h,n+'/'+rel)
        def modular(rel):return need(n+'/modular/'+rel)
    else:
        path=need('checkpoints/'+tag+'.zip')
        ensure(digest(path.read_bytes())==mf['zip_sha256'],str(path))
        with ZipFile(path) as z:
            ensure(z.testzip() is None and len(z.infolist())==len(files) and set(z.namelist())==set(files),tag)
            for rel,h in files.items():
                ensure(digest(z.read(rel))==h,rel)
                if rel.startswith('checks/'):
                    local='checks/'+('tex/' if rel.endswith('.log') else '')+n+'/'+rel.split('/')[-1]
                elif rel.startswith('modular/'):
                    local=n+'/'+rel.split('/')[-1]
                elif rel in (title+'.tex','guide-zh.tex'):
                    continue
                else:
                    local=n+'/'+rel
                ensure(digest(inside(local))==h,local)
        def modular(rel):return need(n+'/'+rel)
    def merge(rel):
        source=modular(rel).read_text(encoding='utf-8-sig')
        def sub(m):return '\n'+merge(m[1].removesuffix('.tex')+'.tex').rstrip()+'\n'
        return re.sub(r'\\input\{([^}]+)\}',sub,source)
    report={'version':version,'members':len(files),'layout':'expanded' if expanded else 'modular'}
    keys=set()
    for stem in (title,'guide-zh'):
        info=vr['documents'][stem]
        rel=n+'/'+stem
        pdf=inside(rel+'.pdf')
        ensure(info['byte_identical'] and digest(pdf)==info['sealed_sha256']==info['rebuilt_sha256']
               ==merged[rel]['sha256'],rel+'.pdf')
        tex=merge(stem+'.tex')
        ensure(digest(tex.encode('utf-8'))==files[stem+'.tex'],rel)
        stats,refs=scan(tex)
        if stem=='guide-zh':
            ensure(len(re.findall(r'^\\openpage\{',tex,re.M))==info['pages'],rel)
        else:
            keys.update(refs)
        ensure(info['pages']==merged[rel]['length'],rel)
        stats['pages']=info['pages']
        report[stem]=stats
    return report,keys

def verify():
    report={'start_utc':utc(),'papers':{},'files_in_edition':None}
    if (ROOT/'MANIFEST.json').is_file():
        data=record('MANIFEST.json')
        for path,h in data['files'].items():
            ensure(digest(inside(path))==h,path)
        report['files_in_edition']=len(data['files'])
    reading=record('checks/reading.json')
    ensure(reading['passed'] and reading['sha256']==digest(inside('KAM-reading.pdf')),'reading edition')
    ensure(reading['render']['identical_pages']==reading['pages']-1==115,'page comparison')
    entries={i['rel']:i for i in reading['documents']}
    ensure(len(entries)==6 and reading['contents']==6,'reading contents')
    pos=2
    for d in entries.values():
        ensure(d['first']==pos and d['last']==pos+d['length']-1,d['rel'])
        pos+=d['length']
    ensure(pos-1==reading['pages'],'page count')
    keys=set()
    for k,(version,title) in EDITION.items():
        detail,bib=check_paper(k,version,title,entries)
        report['papers'][k]=detail
        keys.update(bib)
    b=record('checks/bibliography.json')
    raw=inside('references.bib')
    other=re.findall(r'^@\w+\{(\w+),',raw.decode('utf-8-sig'),re.M)
    ensure(b['passed'] and b['bib_sha256']==digest(raw) and b['ams_log_sha256']==digest(inside('checks/bibliography.log')),'BibTeX record')
    ensure(keys==set(other) and len(keys)==len(other)==24,'BibTeX keys')
    ensure(len(b['crossref'])==17 and all(i['doi'] in raw.decode() for i in b['crossref'].values()),'DOI mismatch')
    refs=0
    for f in ('README.zh.md','I/README.md','II/README.md','III/README.md',
              'verification/README.zh.md','verification/bibliography.md',
              'I/review/scope-zh.md','II/review/scope-zh.md','III/review/scope-zh.md'):
        for path in re.findall(r'\]\(([^()]+)\)',need(f).read_text(encoding='utf-8-sig')):
            if path.startswith(('https://','http://','#')):continue
            need(Path(f).parent/path.split('#')[0])
            refs+=1
    report.update(passed=True,edition_pages=reading['pages'],checked_local_links=refs,
                  bib_keys=len(keys),corrupt_reference_controls=negative_controls(),end_utc=utc())
    return report

def main():
    if sys.version_info<(3,10):
        raise SystemExit('Python 3.10+ required.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json',action='store_true')
    args=parser.parse_args()
    result=verify()
    if args.json:
        print(json.dumps(result,ensure_ascii=False,indent=2))
    else:
        for k,d in result['papers'].items():
            print('PASS',k,d['version'],d['members'],'members',d['layout'])
        print('PASS',result['edition_pages'],'pages,',result['bib_keys'],'bibliography entries,',
              result['checked_local_links'],'local Markdown links.')
        print('Four bad reference controls rejected. No arithmetic certificates run by this command.')
if __name__=='__main__':
    main()
