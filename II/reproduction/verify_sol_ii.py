"""Paper II: independent arithmetic endpoints, projected columns and counterexamples."""
from bisect import bisect_right
import cmath
from datetime import datetime, timezone
from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, isqrt, pi, sin
from pathlib import Path
from time import perf_counter

ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]/"work"/"joint-fourier-recovery"
SOURCES=("paired-mode-followup/full/uniform.tex","paired-mode-followup/full/finite.tex",
         "paired-mode-followup/full/project.tex","historical-divisors.tex",
         "critical-example.tex","regularity-extension.tex","linear-tail-criterion.tex")


def convergents(digits):
    p0,p=1,0
    q0,q=0,1
    out=[(p,q)]
    for j in digits:
        p0,p=p,j*p+p0
        q0,q=q,j*q+q0
        out.append((p,q))
    return out


def offsets():
    rows=[]
    for digit in (1,2,8):
        cf=convergents([2,1,1,2]+[digit,1,1]*8)
        p,q=cf[-1]
        ds=[den for _,den in cf]
        for left,next_den in zip(ds,ds[1:]):
            if next_den>q//10:
                continue
            for k in {max(1,(left-1)//8),max(1,(left+7)//8),max(1,next_den//8)}:
                j=bisect_right(ds,8*k)-1
                if j+1>=len(ds):
                    continue
                P,Q=ds[j:j+2]
                if Q>q//10:
                    continue
                assert P<=8*k<Q
                n=(k+P-1)//P
                i=n*P
                assert k<=i<k+P<=9*k
                def norm(w):
                    d=w*p%q
                    return F(min(d,q-d),q)
                assert norm(i)<=n*norm(P)
                assert norm(P)<F(1,Q)
                A=5
                active=F(P*P*Q*Q,k**(A+2))
                future=F(1,Q**(A-2))
                lower=max(F(1,i**A)/norm(i)**2,F(1,Q**A)/norm(Q)**2)
                assert lower>=max(active/(9**(A+2)),future)
                rows.append((k,P,Q,i))
    assert rows
    # Explicit equality: last denominator no bigger than 8k.
    ds=[1,2,8,33,41]
    assert ds[bisect_right(ds,8)-1]==8
    assert ds[bisect_right(ds,8-1)-1]!=8
    return {"cases":len(rows),"probe":rows[:15],
            "cutoff_equality_negative":"P=8k belongs on the lower side."}


def finite_endpoint():
    A,tau,gamma=5,2,F(1,20)
    examples=[]
    for k in (1,2,7,17,30):
        H=8*k**A/gamma**2
        assert H.denominator==1
        cap=int(H)
        # For any j>=cap+1, bound the unseen tail by gamma^-2 j^(2tau-A).
        omitted=gamma**-2/F(cap+1)**(A-2*tau)
        visible_floor=F(1,4*k**A)
        assert omitted<visible_floor/2
        examples.append({"k":k,"finite_scan_through":cap,"omitted_bound":omitted})
    basis=F(9,16)
    probes=[]
    for n in (8,13,20):
        prefix=[1]*n
        P=convergents(prefix)[-1][1]
        for tau in (F(1),F(3,2),F(2)):
            if tau==1:
                jump=32
            elif tau==F(3,2):
                jump=isqrt(32**2*P)
            else:
                jump=32*P
            Q=convergents(prefix+[jump])[-1][1]
            # d_P <= 2pi/Q, and 4pi²<40. All-one reference has
            # ||i omega||>1/(3i), hence d_i>4/(3i).
            peak=F(Q*Q,40*P**int(2*tau))
            assert peak/2>2*basis
            probes.append({"prefix_length":n,"tau":tau,"late_q":P,"next_q":Q,
                           "common_prefix_error_bound":F(1,P*P),
                           "original_rho_upper":basis,"modified_rho_lower":peak})
    return {"strict_regularization_examples":examples,"critical_negative":probes,
            "reason":"A=2tau does not give a decaying a priori tail and the two factor-two intervals are disjoint."}


def circle(z):
    return (1-z*z)/(1+z*z),2*z/(1+z*z)


def dominant_row():
    rows=[]
    for n in (8,16,64,256):
        for z0,z1 in ((F(0),F(1,n)),(F(1,n),F(1,n)+F(1,n**3)),
                      (F(1,n)+F(1,n**3),F(1,n))):
            p,a=circle(z0)
            p0,b=circle(z1)
            assert p*p+a*a==p0*p0+b*b==1
            Delta2=(p-p0)**2+(a-b)**2
            residual=p-abs(p0)-Delta2/2
            assert residual<=0 or residual*residual<=Delta2*(2-2*p)
            if z0==0:
                assert p-p0==Delta2/2>0
                assert p-p0>F(49,100)*Delta2
            if z0>0 and z1>z0:
                t=F(1,n**4)
                q=F(1,n)
                assert q*q>t
                assert q*q*Delta2<=25*t*t
                assert Delta2>t*t
                assert 0<p-p0<5*t
                rows.append({"n":n,"p":p,"q":q,"t":t,"column_loss_over_t":(p-p0)/t,
                             "Delta_squared_over_t_squared":Delta2/(t*t)})
    # q<=sqrt(t), maximize p+q sqrt(1-p²)=sqrt(1+q²)<=1+q²/2.
    for n in range(2,20):
        q=F(1,n);t=q*q
        assert (1+t/2)**2>=1+q*q
    return {"cases":rows,"negative_control":"Removing Delta²/2 fails already for f=v and any nontrivial f0."}


def projected_band():
    rows=[]
    P=8
    size=1024
    for L in (79,80,81):
        phase=[cmath.exp(1j*(2*pi*L*x/size+.8*sin(2*pi*P*x/size)))
               for x in range(size)]
        band=list(range((9*L+9)//10,(11*L)//10+1))
        weights={i:abs(sum(f*cmath.exp(-2j*pi*i*x/size) for x,f in enumerate(phase))/size)
                 for i in band}
        projected=sum(a for i,a in weights.items() if i%P==0)
        unfiltered=sum(weights.values())
        assert unfiltered>.7
        if L%P:
            assert projected<1e-10
        else:
            assert projected>.9 and set(i for i in band if i%P==0)=={72,80,88}
        rows.append({"carrier":L,"band":band,"projected":projected,"unfiltered":unfiltered})
    r=F(5)
    assert (1+F(1,116))/(r+F(1,2))==F(117,638)
    D=17
    grid=[circle(F(i,D)) for i in range(-D,D+1)]
    assert all(x*x+y*y==1 for x,y in grid)
    assert (-1,0) not in grid and (1,0) in grid
    return {"floating_projection":rows,"sparse_count_exponent":F(117,638),
            "mesh_points_without_negative_half":len(grid),
            "negative_control":"The unfiltered phase has substantial mass for L=79 and 81; projection by P annihilates it."}


def error_exponents():
    rows=[]
    for tau in (F(1),F(3,2),F(2),F(5)):
        for r in (2*tau+1,2*tau+F(3,2),2*tau+5):
            for A in (2*tau,r):
                s=r-A
                primary=1+2*tau-r
                # Both terms of the low carrier control are maximal at P/k=O(1).
                assert 2*tau-2/A>=0 and 2*(tau-1)>=0 and primary<=0
                # At high L, combine rho L^A with the global L^(2tau).
                assert 2*tau+A+1-r-A==primary
                # Low denominator branch after normalizing by rho:
                # (Q/P)^2 k^(3-r) and Q² k^(1-r), each bounded by k^primary.
                assert 2*(tau-1)+3-r==2*tau+1-r
                B=A+2*tau+6
                assert B>A+2*tau+5
                mesh_column=2*tau+2-B
                mesh_projected=2*tau+F(5,2)-B
                assert max(mesh_column,mesh_projected,1-B,F(3,2)-B)<-A-1
                rows.append({"tau":tau,"r":r,"A":A,"s":s,"low_and_high_slack":-primary,
                             "mesh_column_power":mesh_column,"mesh_projected_power":mesh_projected})
    return rows


def historical():
    r,b,t=F("5.01"),F("1.72"),F("-.004")
    alpha=(2+b*r)/(r+2)
    assert alpha==F(26543,17525)
    low=2+2*b-(r+2)*alpha
    high=(2-r)*b
    assert low==high
    D_plus=(6-r)/2
    D_minus=2-r+2*b
    assert D_plus==F(".495") and D_minus==F(".43")
    assert alpha+t+D_minus-2<0
    ratio_exponent=(alpha+t+D_plus-2)/2
    assert ratio_exponent==F(3911,1402000)
    assert (F(".1")-F(".05"))/2==F(1,40)
    gcd_cases=0
    for P in (8,17,32,55):
        for m in range(1,P+1):
            g=gcd(m,P)
            for j in (-7,-2,0,3,11):
                carriers=[L for L in range(20,20+P) if L%g==0 and (L+j*m)%P==0]
                assert len(carriers)==1
                gcd_cases+=1
    endpoints=[]
    for tau in (F(1),F(3,2),F(2),F(3),F(100)):
        R=max(F(2),3-2/tau)
        nu=min(F(2),R-1)
        assert 2-2/tau-nu<=0 and 2-2/tau+1-R<=0
        endpoints.append({"tau":tau,"R":R,"far_exp":2-2/tau-nu,
                          "Cauchy_exp":2-2/tau+1-R})
    return {"alpha":alpha,"tail_power":high,"history_upper":D_plus,
            "history_lower":D_minus,"proven_comparator_gap_power":ratio_exponent,
            "critical_enhancement_power":F(1,40),"gcd_residue_cases":gcd_cases,
            "sufficient_regularity_endpoints":endpoints}


def main():
    start,clock=datetime.now(timezone.utc),perf_counter()
    data={name:fn() for name,fn in (
        ("zones",offsets),("finite_endpoint",finite_endpoint),("dominant_row",dominant_row),
        ("projected_band",projected_band),("history_error_exponents",error_exponents),
        ("historical",historical),
    )}
    data.update(start_utc=start.isoformat(),end_utc=datetime.now(timezone.utc).isoformat(),
                elapsed_seconds=perf_counter()-clock,passed=True,
                sources={name:sha256((WORK/name).read_bytes()).hexdigest() for name in SOURCES},
                script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                limits="Exact rational identities and finite proxies except for sampled Fourier phase. "
                       "No full nonlinear or infinite-frequency theorem, bit complexity, or sharp constants.")
    (ROOT/"sol-independent.json").write_text(json.dumps(
        data,default=str,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("PASS",data["elapsed_seconds"])


if __name__=="__main__":
    main()

