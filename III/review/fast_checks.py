"""Exact arithmetic checks for the fixed-radius reduction and vertex ledger.
Run with python -B without optimization. No file output.
"""
from fractions import Fraction as F
z=F(0); a=F(26543,17525); r=F("5.01"); L=a+F(".0008"); e=(a-F("1.505"))/2
u=F(101,602); q=F("1.72")
start=F(".49999")
s=F(".0484")
assert start*(8-r)-(F(".5")-start)*159996<0
for j,b in enumerate(["0",".048284",".139487",".495"],1):
    assert max(z,u*(j-r+4)/(2*q),u*(j-r+2*q)/q,F(".5")*(j+2-r))<=F(b)
assert u*(1+1/q)<F(".2654")
ga=-r*start; assert ga==F("-2.5049499")
C=F(".605")
assert C+s+3+2*ga<F("-1.35649")
assert C+s-F("1.336")+1+ga<F("-2.18754")
assert L+F(".0484")-F(".1205")+1+ga<F("-.0616")
assert L+F(".26")+F(".5")+ga<F("-.2295")
assert L+F(".26")-F("1.5")+F("1.5")+ga<F("-.7295")
assert F(".168")+1+ga<F("-1.336")
assert max(F(".217"),F(".168")+s)+1+ga<F("-1.28")
assert 2*L-1-F("2.18")<0
assert e-F(".0008")*(r+F("1.5"))<0
assert L+2-r*F(".71")+e+F(".0004")<F("-.0365")
assert L-q+e+F(".0004")<F("-.1994")
m=F(".156"); w=F(".00958"); b=a-F("1.5")
assert b+s-F(".5")<F("-.437")
assert F("-.36")+m+b<F("-.189")
assert F("-.379")+m+b<F("-.189")
assert b+w+F(".00030")<F(".025")
assert L-F("1.30")-F(".437")+m<F("-.06")
assert L-F("1.28")+m-F(".5")<F("-.06")
assert 2*u-F(".12")*(r-2)<F("-.0256")
assert F(".4950501")-F(".5")+b<F(".00965")
assert F(".19")+F(".216")+b+s+F(".00193")-F(".505")<F("-.034")
assert F(".27")+F(".0658")+b+s+F(".00193")-F(".505")<F("-.104")
assert F(".4950501")-F(".437")<F(".059")
assert w+F(".00012")+F(".156")<F(".189")
print("fast, rational, analytic strict comparison checks passed")

# Vertex enumeration from the enlarged domains in exponent-ledger.tex.
from fractions import Fraction as f
def vec(s):return list(map(f,s.split()))
edges=vec('-.025 -.016 -.009 0 .01 .02 .03 .04 .0485')
ds=vec('.146 .115 .086 .072 .060 .045 .030 .016')
lst=[]
for i,d in enumerate(ds):
 A=edges[i]-f('.00005');B=edges[i+1]+f('.00005');c=f('.00015');a=f('.01459');W=f('.00958')
 for w in [f(0),W,A+a,B+a,-a-2*c-A,-a-2*c-B]:
  for g in [f(0),w+c,(w-a-A)/2,(w-a-B)/2]:
   for s in [A,B,-a+w-2*g]:
    if not(0<=w<=W and 0<=g<=w+c and A<=s<=B and s>=-a+w-2*g):continue
    for mu0 in [d-w-f('.0002'),d]:
     for ep in [0,W]:
      mu=mu0+ep
      t=w-g+f('.0002')
      m=2*t+f('.0001')
      l=f('.51457')+mu0;L=f('.51538')+mu0
      b=(5*(l-w-f('.0022'))-(s+f('.00965')-w))/6
      v=max(f('.1205')+max(0,s+f('.01458')-w+2*g),L+s-b+2*t+f('.00035'),L+3*s-f('.5')+4*t+f('.00035'))
      p=(b+max(f('.2654')-v,v+m))/f('2.01');r=(b+f('.5')-mu)/f('2.01')
      lst.append((3*s-v+b-p-m,l+3*s-v-m-p,f('.36')-mu+2*s-v-m,f('.5')-r-4*t,b+2*s-v-m))
print(len(lst))
print([min(z) for z in zip(*lst)])
assert [min(z) for z in zip(*lst)]==vec('316177/120600000 185463/1675000 817/25000 75419/10050000 171097/600000')

