"""Outward enclosures for all eight residue classes of the p=8 Bessel test.
No FFT grid is used.  Only integers and fractions enter the assertions.
"""
from fractions import Fraction as F
from math import factorial, isqrt
import json

P = 8
D = 10**150
def root_floor(n, power):
    for _ in range(power):
        n = isqrt(n)
    return n

a = root_floor(P * D**8, 3)
assert a**8 < P * D**8 < (a+1)**8
lo, hi = F(a,D), F(a+1,D)  # bracket 8^(1/8)
X = (64*lo**2,64*hi**2)   # 8^(9/4)
assert 26<X[0]/4<X[1]/4<27 and 53<X[0]/2<X[1]/2<54

def bj(n,H=220):
    """J_n(8^(9/4)) from consecutive truncations.  Form integer sums
    for powers 0,1,2,3 of 8^(1/4), taking a common factorial denominator.
    The term ratio above H is < 0.06. The series alternates."""
    assert H%2==0 and X[1]**2/(4*(H+1)*(H+n+1))<F(6,100)
    den = factorial(H+1)*factorial(H+1+n)
    nums = [0]*4
    interval = []
    for j in range(H+2):
        q,r=divmod(n+2*j,4)
        z=den//(factorial(j)*factorial(j+n))
        nums[r] += (-1)**j * z * (32**(n+2*j)) * (8**q)
        if j>=H:
            low=sum(v*(lo if v>=0 else hi)**(2*i) for i,v in enumerate(nums))/den
            high=sum(v*(hi if v>=0 else lo)**(2*i) for i,v in enumerate(nums))/den
            interval.append((low,high))
    lower,upper = interval[1][0],interval[0][1]
    assert 0<upper-lower<F(1,10**65)
    assert lower*upper>0
    return min(abs(lower),abs(upper)),max(abs(lower),abs(upper))

def show(ab):
    # Outward integer rounding for display, including the upper endpoint.
    def decimal(k):
        return f"{k//10**14}.{k%10**14:014d}"
    return [decimal(ab[0]*10**14//1),decimal(-((-ab[1]*10**14)//1))]

def solve():
    assert __debug__
    b={n:bj(n) for n in range(27,54)}
    modes=[[n for n in b if n%P==j] for j in range(P)]
    v=[(sum(b[n][0] for n in ns)/hi,sum(b[n][1] for n in ns)/lo) for ns in modes]
    mean=tuple(sum(x[j] for x in v)/P for j in range(2))
    assert modes[0]==[32,40,48]
    assert F("0.0294232019723")<v[0][0]<v[0][1]<F("0.0294232019724")<F(1,20)
    assert mean[0]>F(13,100)
    best=max(range(P),key=lambda j:v[j][0])
    assert v[best][0]>max(x[1] for j,x in enumerate(v) if j!=best)
    assert v[best][0]>mean[1]
    return dict(modulus=P,indices=modes,normalized=[show(x) for x in v],
                normalized_average=show(mean),best_residue=best,
                zero_above_reference=v[0][0]>F(1,20),
                maximum_above_reference=v[best][0]>F(1,20),
                passes=True)
if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    print(json.dumps(solve(),indent=2))
