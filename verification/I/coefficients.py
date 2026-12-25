"""Finite-field checks of Paper I formal coefficients."""
import random, time
from datetime import datetime,timezone,timedelta
from functools import lru_cache
clock=time.perf_counter()
local=lambda:datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='milliseconds')
print("start",local())
count=cases=zerorhs=nontrivial_const=0
@lru_cache(None)
def subsets(s):
    out=[s]
    while out[-1]: out.append((out[-1]-1)&s)
    return tuple(out)
def run(labels,mod,rotation,*,retain_constant=True):
    global count,cases,zerorhs,nontrivial_const
    n=len(labels); final=(1<<n)-1
    def ph(k): return pow(rotation,k,mod)
    wave=[sum(k for j,k in enumerate(labels) if (1<<j)&s) for s in range(final+1)]
    def product(a,b,s):return sum(a[t]*b[s^t] for t in subsets(s))%mod
    def expcoeff(u,lam,allowed):
        ans={0:1}
        for s in reversed(subsets(allowed)[:-1]):
            j=s&-s
            ans[s]=lam*sum(u[t]*ans[s^t] for t in subsets(s) if t&j)%mod
        return ans
    direct={0:0}
    for s in range(1,final+1):
        rhs=sum(expcoeff(direct,k,s^(1<<i))[s^(1<<i)] for i,k in enumerate(labels) if s&(1<<i))%mod
        kk=wave[s]
        if kk==0:
            assert rhs==0
            direct[s]=0; zerorhs+=1
        else: direct[s]=rhs*pow((ph(kk)+ph(-kk)-2)%mod,-1,mod)%mod
    red={0:0}
    for s in range(1,final+1):
        i=max((j for j in range(n) if s&(1<<j)),key=lambda j:abs(labels[j]))
        tag=1<<i; bg=s^tag; k=labels[i]
        tags=list(reversed(subsets(bg)))
        hp={t:(1 if t==0 else wave[t]*red[t]%mod) for t in tags}
        sh={t:hp[t]*ph(wave[t])%mod for t in tags}
        aa={t:product(hp,sh,t) for t in tags}
        ai={0:1}
        for t in tags[1:]: ai[t]=-sum(aa[u]*ai[t^u] for u in subsets(t) if u)%mod
        g=expcoeff(red,k,bg)
        z={}
        for t in tags:
            rhs=product(hp,g,t); j=k+wave[t]
            if j==0: assert rhs==0; z[t]=0
            else:z[t]=rhs*pow((1-ph(-j))%mod,-1,mod)%mod
        # Scalar mean-correction via triangular multiplication, tracking the marked frequency.
        mean_ai={t:ai[t] if wave[t]==0 else 0 for t in tags}
        c={}
        for t in tags:
            val=product(ai,z,t) if k+wave[t]==0 else 0
            c[t]=(-val-sum(mean_ai[u]*c[t^u] for u in subsets(t) if u))%mod
            nontrivial_const+=int(bool(c[t]))
        zc={t:(z[t]+(c[t] if retain_constant else 0))%mod for t in tags}
        w0={}
        for t in tags:
            rhs=product(ai,zc,t);j=k+wave[t]
            if j==0:assert rhs==0, "outer mean compatibility";w0[t]=0
            else:w0[t]=rhs*pow((ph(j)-1)%mod,-1,mod)%mod
        base={t:product(hp,w0,t) for t in tags}
        mean={t:base[t] if k+wave[t]==0 else 0 for t in tags}
        red[s]=(base[bg]-product(hp,mean,bg))%mod
        assert red[s]==direct[s], (labels,s,red[s],direct[s])
        count+=1
    cases+=1
    return direct
rng=random.Random(61803)
for mod,rot in ((1000003,2),(1000033,5)):
 for n in range(1,9):
    for labels in ([1]*n,[1]*(n-1)+[13],([1,-1,3,-3,1,-1,2,-2])[:n], [rng.choice((-5,-3,-2,-1,1,2,3,5)) for _ in range(n)]):
        run(labels,mod,rot)
print("cases",cases,"exact identities",count,"zero-output checks",zerorhs,"nonzero intermediate constants",nontrivial_const,"end",local(),"seconds",round(time.perf_counter()-clock,3))

def cubic_check(direct, labels, mod, rotation):
    """Compare the independent subset recurrence with the printed cubic formula."""
    q = labels[0]

    def A(k):
        divisor = (2-pow(rotation,k,mod)-pow(rotation,-k,mod)) % mod
        return pow(divisor,-1,mod)

    aq, a1, left, right = A(q), A(1), A(q-1), A(q+1)
    centered = aq**2*(2*a1-right-left)
    odd = q*aq*a1*(left-right)
    star = q*q*aq*a1*a1
    # The recurrence omits the i from differentiation. At degree three
    # the ratio of (2 pi i)^2 to the printed normalization is -1.
    assert (-direct[7]-centered-odd-star) % mod == 0
    return (odd % mod != 0, (-direct[7]-centered-star) % mod != 0)


for prime, rotation in ((1000003,2),(1000033,5)):
    for q in (2,3,8,13,21,55,89,144):
        labels = (q,1,-1)
        first, second = cubic_check(run(labels,prime,rotation),labels,prime,rotation)
        assert first and second, ("omitted shifted-divisor term",prime,q)
try:
    run((1,-1,3,-3),1000003,2,retain_constant=False)
except AssertionError as error:
    assert error.args and error.args[0] == "outer mean compatibility"
    print("PASS: suppressing the mean correction breaks outer compatibility.")
else:
    raise AssertionError("The missing-constant control did not fail.")
print("PASS: 16 printed cubic identities and 16 omitted odd-term controls.")

