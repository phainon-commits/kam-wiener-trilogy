"""Paper III independent rational cross-check. Python -B, no output files."""
from fractions import Fraction as F
from itertools import combinations, product
if not __debug__:
    raise SystemExit('Please use Python without -O for all checks.')

def values(seq): return [F(k) for k in seq.split()]
def intersection(triple):
    rows=[list(row) for row in triple]
    for j in range(3):
        k=next((i for i in range(j,3) if rows[i][j]),None)
        if k is None:return None
        rows[j],rows[k]=rows[k],rows[j]
        rows[j]=[F(x,rows[j][j]) for x in rows[j]]
        for i in range(3):
            if i!=j: rows[i]=[x-rows[i][j]*y for x,y in zip(rows[i],rows[j])]
    return tuple(r[-1] for r in rows)

cuts=values('-.025 -.016 -.009 0 .01 .02 .03 .04 .0485')
lags=values('.146 .115 .086 .072 .060 .045 .030 .016')
records=[]
for i,d in enumerate(lags):
    # x=(w,gamma,sigma), halfspaces n.x<=d
    planes=[(-1,0,0,0),(1,0,0,F('.00958')),(0,-1,0,0),
            (-1,1,0,F('.00015')),(0,0,-1,F('.00005')-cuts[i]),
            (0,0,1,F('.00005')+cuts[i+1]),(1,-2,-1,F('.01459'))]
    vertices=set()
    for abc in combinations(planes,3):
        point=intersection(abc)
        if point and all(sum(a*x for a,x in zip(row,point))<=row[-1] for row in planes):
            vertices.add(point)
    assert len(vertices)==(4,10,10,8,8,8,8,8)[i]
    print("class",i+1,"3D vertices",len(vertices))
    for w,g,s in sorted(vertices):
        for bar,eps in product((d-w-F('.00020'),d),(0,F('.00958'))):
            mu=bar+eps
            n=max(0,s+F('.01458')-w+2*g)
            vc=F('.1205')+n
            l,u=F('.51457')+bar,F('.51538')+bar
            la=s+F('.00965')-w
            beta=(5*(l-w-F('.0022'))-la)/6
            rchi=(beta+F('.5')-mu)/F('2.01')
            s0=w-g+F('.0002')
            m=2*s0+F('.0001')
            v=max(vc,u+s-beta+2*s0+F('.00035'),u+3*s-F('.5')+4*s0+F('.00035'))
            q=max(F('.2654')-v,v+m)
            p=(beta+q)/F('2.01')
            loss=(la+beta)/5
            assert beta+loss+F('.00193')-l==-w-F('.00027')
            assert v+p==(beta+max(F('.2654')+F('1.01')*v,F('3.01')*v+m))/F('2.01')
            row=[3*s-v+beta-p-m,l+3*s-v-m-p,F('.36')-mu+2*s-v-m,
                 F('.5')-rchi-4*s0,beta+2*s-v-m]
            extra=[s0,v+m,beta,rchi,loss,vc,mu,(beta+v+m)/F('2.01')]
            records.append((i+1,row,extra))
for j,expected in enumerate(values('316177/120600000 185463/1675000 817/25000 75419/10050000 171097/600000')):
    best=min((r[j],i) for i,r,_ in records)
    print('margin',j+1,best)
    assert best[0]==expected
for j,k in enumerate(['s0','v+m','beta','rchi','grid','vc','mu','p upper increasing branch']):
    arr=[z[j] for _,_,z in records]
    print(k,float(min(arr)),float(max(arr)))
    if j==0: assert min(arr)>=F('.00005') and max(arr)<=F('.00978')
    if j==2: assert F('.416')<min(arr)<=max(arr)<F('.549')
    if j==3: assert F('.441')<min(arr)<=max(arr)<F('.456')
    if j==4: assert F('.091')<min(arr)<=max(arr)<F('.109')
    if j==5: assert F('.1205')<=min(arr)
    if j==6: assert F('.00622')<=min(arr)<=max(arr)<=F('.15558')
    if j==1: assert max(arr)<=F('.23616')
    if j==7: assert max(arr)<F('.346')
assert (F('.549')+F('.2654')-F('.1205'))/F('2.01')<F('.346')
assert (F('.416')+F('.1327'))/F('2.01')>F('.27')
assert len(records)==256
print('ledger rows',len(records))

# Test lower edge on both L and W. These are separate losses.
alpha=F(26543,17525)
a=alpha-F('1.5')
b=F('0.0000004')
lo=F('1.505')-b
hi=alpha+F('.0008')
mu=F('.15558')
Arc=F('.00193')
curv=F('.5')-a-b
bounds={
    'a': F('.01458')-a-b,
    'epsilon':F('.00958')-(alpha-lo),
    'degree':Arc-(F('.4950501')-curv)/5,
    'grid':F('.00965')-(F('.4950501')-curv),
    'row':F('.021')-Arc-a-b,
    'near shift':curv-F('.0484')-F('.437'),
    'global derivative':F('.059')-(F('.4950501')-F('.437')),
    'id fast':F('.011')-(hi-F('1.5049499')),
    'first insertion':-F('.034')-(F('.19')+F('.216')+a+b+F('.0484')+Arc-(lo-1)),
    'second insertion':-F('.104')-(F('.27')+F('.0658')+a+b+F('.0484')+Arc-(lo-1)),
    'slope uniqueness':F('.19')-a-b-mu,
    'rational':F('.36')-mu-a-b-F('.189'),
    'B floor':F('.01459')-a-b,
    'fine uniqueness':F('.025')-a-b-F('.00958')-F('.00030'),
    'far 1':lo+curv-F('1.5')-Arc-F('.47'),
    'far 2':lo+2*curv-2-F('.47'),
    'It':-F('.06')-(hi-F('1.30')-F('.437')+mu),
    'It slow':-F('.06')-(hi-F('1.28')+mu-F('.5')),
    'B0 Taylor after conversion':-F('.189')-(F('.995')-2*(F('.5')+F('.437'))+F('.5')+mu+a+b),
    'coarse b':F('.120')*F('3.01')-2*F(101,602)-F('.0255'),
    'previous jump':F('.2654')-F(101,602)*(1+F(25,43)),
}
for key,x in bounds.items():
    print(key,float(x))
    assert x>0,key
# Exact discrete version of the Poisson normalization. On grid size n
# subgroup frequencies mP, orthogonality is n/P on grid congruences.
import cmath, math
checks=0
for U,P in [(5,28),(7,53),(9,85)]:
    n=3*P*U
    for nu,cell in product((1,2,3),(0,1)):
        tau=nu*n//U
        f={i:cmath.exp(1j*(i*i/143+cell)) for i in range(3*P//4,2*P)}
        g={i:cmath.exp(1j*(i/157+i*i/90)) for i in range(P//3,5*P//2)}
        def vec(a,shift):
            return [sum(v*cmath.exp(-2j*math.pi*m*P*(i+shift)/n) for i,v in a.items())/n for m in range(n//P)]
        lhs=sum(x*y.conjugate() for x,y in zip(vec(g,tau),vec(f,0)))
        rhs=sum(y*x.conjugate() for i,x in f.items() for j,y in g.items() if (j+tau-i)%(n//P)==0)/(P*n)
        assert abs(lhs-rhs)<1e-12 and abs(lhs-P*rhs)>1e-8
        checks+=1
print('Poisson normalized and dropped-factor negative controls',checks)
