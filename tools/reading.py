"""Rebuild the navigable edition from the six PDFs. Python 3.12.
Requires pypdf>=6.21, reportlab 4.4, Pillow, pdftoppm. No network use.
Use --font-dir for local SimHei and Microsoft YaHei on the cover.
"""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
from datetime import datetime, timezone
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
from tempfile import mkdtemp

from PIL import Image, ImageChops
from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from pypdf.generic import ArrayObject, Fit, NameObject, TextStringObject
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
PARTS = [
    ('I', 'response', '不变圈的 Taylor 余项与最佳多项式逼近',
     '在同一外力球上，逐半径比较固定展开与可随半径改变的多项式。'),
    ('II', 'recovery', '用外力的有限个 Fourier 系数恢复不变圈',
     '当截止和半径一同变化时，用一对未知频率刻画最坏恢复误差的主项。'),
    ('III', 'resonances', '更早的共振怎样改变恢复误差',
     '在正则性指数 5.01 的例子中，分辨多频作用何时改变常数，何时改变幂次。'),
]
W, H = 595.28, 841.89
TEAL, INK, GRAY, LIGHT = '#006b65', '#193147', '#4f6474', '#adc9c9'
TITLE = '不变圈的定量响应'
UTC = lambda: datetime.now(timezone.utc).isoformat()
sha = lambda data: hashlib.sha256(data).hexdigest()

def cover(items, fonts):
    for name, file in [('Black', fonts/'simhei.ttf'), ('Han', fonts/'msyh.ttc'),
                       ('Roman', Path(reportlab.__file__).parent/'fonts/Vera.ttf'),
                       ('Bold', Path(reportlab.__file__).parent/'fonts/VeraBd.ttf')]:
        pdfmetrics.registerFont(TTFont(name, str(file), subfontIndex=0))
    buf = BytesIO()
    c = Canvas(buf, pagesize=(W,H), initialFontName='Roman', initialFontSize=10,
               pageCompression=1, invariant=1)
    c.setTitle(TITLE)
    c.setAuthor('')
    links = []
    L, R, X = 59, W-59, 106
    def put(x,y,string,f='Han',size=10,color=INK,align='left',limit=None):
        width = pdfmetrics.stringWidth(string,f,size)
        if limit and width>limit:
            size *= limit/width
            width = pdfmetrics.stringWidth(string,f,size)
        u = x if align=='left' else x-width
        assert u>=L-.1 and u+width<=R+.1 and size>=8.3, (string,u,width,size)
        for a in set(string):
            assert ord(a) in pdfmetrics.getFont(f).face.charToGlyph, (f,a)
        c.setFont(f,size)
        c.setFillColor(HexColor(color))
        c.drawString(u, y, string)
        return width
    def rule(x,x2,y,color=LIGHT,size=.5):
        c.setLineWidth(size)
        c.setStrokeColor(HexColor(color))
        c.line(x, y, x2, y)
    rule(L,R,783,TEAL,1.3)
    put(L,762,'INVARIANT CIRCLES    /    THREE MANUSCRIPTS','Bold',8.6,TEAL)
    put(R,762,'25 DECEMBER 2026','Roman',8.6,GRAY,'right')
    put(L,695,TITLE,'Black',32,INK)
    put(L+1,663,'广义标准映射的三篇英文研究稿与中文证明导读','Han',13,GRAY)
    for i,(letter,base,zh,blurb) in enumerate(PARTS):
        primary, guide = items[i*2:i*2+2]
        y = 611-153*i
        rule(L,R,y)
        put(L,y-34,letter,'Bold',16,TEAL)
        put(X,y-34,zh,'Black',16.3,INK)
        put(X,y-56,str(primary['reader'].metadata.title),'Roman',9.7,GRAY,limit=R-X)
        put(X,y-84,blurb,'Han',10.7,INK,limit=R-X)
        for j,(word,doc) in enumerate([('英文论文',primary),('中文证明导读',guide)]):
            x = X+j*185
            a,b = doc['start']+1,doc['start']+doc['length']
            w = put(x,y-119,word,'Han',10.1,TEAL)
            w += 12 + put(x+w+12,y-119,f'{a}–{b}','Bold',10,TEAL)
            rule(x,x+w,y-125,TEAL,.45)
            links.append(((x-4,y-130,x+w+5,y-103), a-1))
    rule(L,R,152)
    put(L,120,'点击上方篇名下的页码进入正文。书签可直达英文各节和每页中文导读。','Han',10.1,INK)
    put(L,100,'页码范围按本合订本计。各篇保留原有页码、公式编号和文献链接。','Han',10.1,INK)
    put(L,62,'匿名研究稿  ·  已作内部交叉复核，尚未经外部同行评议。','Han',9.1,GRAY)
    put(R,62,'01  /  '+str(items[-1]['start']+items[-1]['length']),'Roman',9.1,GRAY,'right')
    c.showPage()
    c.save()
    buf.seek(0)
    return PdfReader(buf), links

def get_items():
    items = []
    start = 1
    for letter, base, *_ in PARTS:
        for stem,role in [(base,'en'),('guide-zh','zh')]:
            rel = letter+'/'+stem
            file = ROOT/(rel+'.pdf')
            data = file.read_bytes()
            r = PdfReader(BytesIO(data),strict=True)
            length = len(r.pages)
            items.append(dict(letter=letter,stem=stem,reader=r,rel=rel,start=start,length=length,
                              sha256=sha(data),prefix=letter+'.'+role+'.',role=role))
            start += length
    return items

def annotations(page):
    return [a.get_object() for a in page.get('/Annots',[])]
def objseq(vs):
    return tuple(str(v) for v in vs)
def target(r,d):
    return r.get_destination_page_number(d),objseq(d.dest_array[1:])

def make(items, fonts, path):
    w = PdfWriter()
    w.add_metadata({'/Title':TITLE+' · 英文论文与中文证明导读','/Author':'',
                    '/Subject':'Taylor remainders, Fourier recovery and earlier resonances',
                    '/Creator':'Research manuscripts · 25 December 2026'})
    w.page_mode = '/UseOutlines'
    first, links = cover(items, fonts)
    w.add_page(first.pages[0])
    ot = []
    def mark(text, pg, parent=None, *, bold=False, opened=False, fit=None):
        ot.append((str(text),pg))
        return w.add_outline_item(str(text),pg,parent=parent,bold=bold,is_open=opened,
                                  fit=fit or Fit.fit())
    mark('目录',0,bold=True)
    for i,item in enumerate(items):
        r, s, prefix = item['reader'], item['start'], item['prefix']
        assert len(w.pages)==s
        for pg in r.pages:
            # Clone annotations only after page insertion. Otherwise pypdf
            # tries to restore the original unqualified labels at write time.
            new = w.add_page(pg,excluded_keys=('/Annots',))
            if '/Annots' in pg:
                new[NameObject('/Annots')] = pg['/Annots'].clone(w)
            for a in annotations(new):
                action = a['/A']
                if action['/S']=='/GoTo':
                    key = str(action['/D'])
                    assert key in r.named_destinations
                    action[NameObject('/D')] = TextStringObject(prefix+key)
                else:
                    assert action['/S']=='/URI'
        for key,d in r.named_destinations.items():
            pg = r.get_destination_page_number(d)
            assert isinstance(pg,int) and 0<=pg<item['length']
            v = ArrayObject([w.pages[s+pg].indirect_reference,*d.dest_array[1:]])
            w.add_named_destination_array(TextStringObject(prefix+key),v)
        if item['role']=='en':
            head = mark(item['letter']+'　'+PARTS[i//2][2],s,bold=True,opened=True)
            main = mark('英文论文',s,head)
            def sub(items,parent):
                last=None
                for d in items:
                    if isinstance(d,list):
                        assert last
                        sub(d,last)
                    else:
                        page=r.get_destination_page_number(d)
                        assert page>=0 and page<item['length']
                        fit=Fit.xyz(d.left,d.top,None) if str(d.typ)=='/XYZ' else Fit.fit()
                        last=mark(str(d.title),s+page,parent,fit=fit)
            sub(r.outline,main)
        else:
            intro = mark('中文证明导读',s,head)
            source = (ROOT/(item['rel']+'.tex')).read_text(encoding='utf-8-sig')
            titles = re.findall(r'^\\openpage\{([^}]+)\}',source,re.M)
            assert len(titles)==item['length']
            for j,title in enumerate(titles):
                assert int(title[:2])==j+1
                mark(title,s+j,intro)
    for rect,pg in links:
        w.add_annotation(0, Link(rect=rect, target_page_index=pg,fit=Fit.fit()))
    names = w.get_named_dest_root()
    unique = {str(names[i]):names[i+1] for i in range(0,len(names),2)}
    assert len(names)==2*len(unique)
    names.clear()
    for key,value in sorted(unique.items()):
        names.extend([TextStringObject(key),value])
    w.write(path)
    return links,ot

def verify(items, path, links, ot):
    r = PdfReader(path,strict=True)
    counts = Counter()
    dst = r.named_destinations
    expected = {}
    assert len(r.pages)==1+sum(i['length'] for i in items)
    assert len(dst)==sum(len(i['reader'].named_destinations) for i in items)
    assert TITLE in r.pages[0].extract_text()
    for item in items:
        src, s, prefix = item['reader'],item['start'],item['prefix']
        for key,d in src.named_destinations.items():
            pg,params = target(src,d)
            expected[prefix+key]=(s+pg,params)
            assert target(r,dst[prefix+key])==expected[prefix+key],key
        for j,orig in enumerate(src.pages):
            merged = r.pages[s+j]
            assert orig.mediabox==merged.mediabox
            assert orig.get_contents().get_data()==merged.get_contents().get_data()
            counts['unchanged_page_streams']+=1
            for a,b in zip(annotations(orig),annotations(merged),strict=True):
                assert a['/Rect']==b['/Rect']
                source,new=a['/A'],b['/A']
                assert source['/S']==new['/S']
                if new['/S']=='/GoTo':
                    assert prefix+str(source['/D'])==str(new['/D'])
                    assert str(new['/D']) in expected
                    counts['internal']+=1
                else:
                    assert source['/URI']==new['/URI']
                    counts['external']+=1
    for a,(rect,pg) in zip(annotations(r.pages[0]),links,strict=True):
        assert all(abs(x-y)<1e-4 for x,y in zip(a['/Rect'],rect,strict=True))
        assert a['/Dest'][0].idnum==r.pages[pg].indirect_reference.idnum
        counts['contents']+=1
    def flatten(seq):
        for d in seq:
            if isinstance(d,list):
                yield from flatten(d)
            else:
                yield (str(d.title), r.get_destination_page_number(d))
    observed=list(flatten(r.outline))
    assert observed==ot,(len(observed),len(ot))
    fontset=set()
    for page in r.pages:
        for f in page['/Resources'].get('/Font',{}).get_object().values():
            fd=f.get_object()
            if '/DescendantFonts' in fd:
                fd=fd['/DescendantFonts'][0].get_object()
            fontset.add(str(fd['/BaseFont']))
            if fd['/Subtype']!='/Type3':
                assert set(fd['/FontDescriptor']) & {'/FontFile','/FontFile2','/FontFile3'}
    out=dict(pages=len(r.pages),destinations=len(dst),bookmarks=len(observed),
             embedded_fonts=len(fontset),**dict(counts))
    return out

def renders(items,path,tmp,width):
    def render(p,label,length):
        dest=tmp/label
        subprocess.run(['pdftoppm','-png','-scale-to-x',str(width),'-scale-to-y','-1',
                        str(p),str(dest)],check=True)
        return [dest.with_name(f'{label}-{j:0{len(str(length))}d}.png') for j in range(1,length+1)]
    n=1+sum(i['length'] for i in items)
    whole=render(path,'collection',n)
    same=0
    for item in items:
        files=render(ROOT/(item['rel']+'.pdf'),item['rel'].replace('/','-'),item['length'])
        for j,p in enumerate(files):
            q=whole[item['start']+j]
            with Image.open(p) as orig,Image.open(q) as new:
                assert orig.size==new.size and orig.mode==new.mode
                assert ImageChops.difference(orig,new).getbbox() is None,(p,q)
            same+=1
    assert same==n-1
    return dict(width_px=width,identical_pages=same,cover_preview=str(whole[0]))

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--font-dir',type=Path,default=ROOT/'_tmp')
    parser.add_argument('--width',type=int,default=810)
    parser.add_argument('--verify-only',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without -O.')
    t0=UTC()
    items=get_items()
    (ROOT/'_tmp').mkdir(exist_ok=True)
    (ROOT/'checks').mkdir(exist_ok=True)
    tmp=Path(mkdtemp(prefix='reading-',dir=ROOT/'_tmp'))
    path=ROOT/'KAM-reading.pdf'
    links,ot=make(items,args.font_dir,tmp/'preview.pdf')
    candidate=path if args.verify_only else tmp/'preview.pdf'
    report=verify(items,candidate,links,ot)
    report.update(start_utc=t0,sha256=sha(candidate.read_bytes()),
                  documents=[{k:v for k,v in i.items() if k not in ('reader','start')}|
                             {'first':i['start']+1,'last':i['start']+i['length']} for i in items],
                  render=renders(items,candidate,tmp,args.width))
    if not args.verify_only:
        path.write_bytes(candidate.read_bytes())
        assert sha(path.read_bytes())==report['sha256']
    report.update(end_utc=UTC(),passed=True)
    raw=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
    dest=tmp/'recheck.json' if args.verify_only else ROOT/'checks/reading.json'
    dest.write_text(raw,encoding='utf-8')
    print(dest)
    print({k:v for k,v in report.items() if k!='documents'})

if __name__=='__main__':
    main()
