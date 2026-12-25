"""Independent arithmetic and finite Fourier controls for Paper III."""
from datetime import datetime, timezone
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from hashlib import sha256
from math import exp, factorial, gcd, isqrt, log
from pathlib import Path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parents[2]/"work/joint-fourier-recovery/paired-mode-followup"
SOURCES=("fixed-radius/paired-recovery.tex","full/statement.tex",
         "full/leading-constant.tex","full/sharpbounds.tex","full/cubic.tex",
         "full/repeat.tex","full/two-true-modes.tex","full/weak-shift.tex",
         "full/smooth-shift.tex","full/phase.tex")
r,b,t=F("5.01"),F("1.72"),F("-.004")
alpha=(2+b*r)/(r+2)


def rootfloor(number,n):
    a=1<<((number.bit_length()+n-1)//n)
    while True:
        x=((n-1)*a+number//a**(n-1))//n
        if x>=a:
            assert a**n<=number<(a+1)**n
            return a
        a=x


def cf_cases(insert=False):
    V,U=5,8
    pV,pU=3,5
    while U<89:
        V,U=U,U+V
        pV,pU=pU,pU+pV
    out=[]
    for case_id in range(3):
        if insert:
            V,U=U,U*U+V
            pV,pU=pU,V*pU+pV
        P,pP=U*U+V,U*pU+pV
        digit=rootfloor(P**18,25)
        Q,pQ=digit*P+U,digit*pP+pU
        assert abs(pP*Q-pQ*P)==1 and gcd(U,P)==gcd(V,P)==1
        out.append((V,U,P,Q,pP,pQ))
        if case_id==2:
            break
        prev,den=P,Q
        prevp,denp=pP,pQ
        target=Q**301
        threshold=rootfloor(target,101)+1
        while den<threshold:
            prev,den=den,den+prev
            prevp,denp=denp,denp+prevp
        assert prev**101 < target<=den**101
        V,U,pV,pU=prev,den,prevp,denp
    return out


def main_powers():
    # G_U(k)=(UP)^2 k^(-r-2) and P^(-r)Q²=U^(-2r+4b).
    G_u_cross=(6+2*r-4*b)/(r+2)
    assert G_u_cross==F(914,701)
    assert 1<G_u_cross<2
    assert alpha==F(26543,17525)
    assert 2+2*b-(r+2)*alpha==(2-r)*b
    assert t+3*b-r==F(".146")
    assert t+(2-r)*b==F("-5.1812")
    lower_budget=(r-4)/2-alpha
    upper_budget=(r-2)/2-alpha
    assert lower_budget<upper_budget<0 and upper_budget-lower_budget==1
    Dplus=(6-r)/2
    active=t+alpha+(2-r+2*b)-2
    loud=(t+alpha+Dplus-2)/2
    assert active<0<loud==F(3911,1402000)
    assert t+(2-r)*b+loud==F(-36300657,7010000)
    assert F(".25") < ((r-2)/(r+F(".5")))/2
    assert 1+(r-1)/4<r/2
    # Powers on the two sides of each individual q cutoff.
    assert -(r+2)<0 and -2*(r+2)+1<0
    return {"U_cross":G_u_cross,"balance_alpha":alpha,"t_times_tail":t+(2-r)*b,
            "T_original_power":t+3*b-r,"predecessor_threshold_m":lower_budget,
            "direct_threshold_m":upper_budget,
            "quiet_P_modulation_power":active,
            "loud_minus_quiet_power":loud,"loud_error_power":t+(2-r)*b+loud}


def realpow(x,e):
    return D(x)**(D(e.numerator)/D(e.denominator))


def contribution(k,q,qp,mass):
    x=max(k,q)
    wx=2*log(qp)-float(r)*log(q)
    if mass:
        amplification=max(0.,(log(float(mass))+log(x)+wx)/2)
    else:
        amplification=0.
    return wx+float(r+2)*(log(q)-log(x))+amplification


def envelope_checks():
    rows=[]
    with localcontext() as ctx:
        ctx.prec=58
        cases=cf_cases()
        for i,(_,U,P,Q,_,_) in enumerate(cases[:2]):
            Uprime=cases[i+1][1]
            # Scan all convergent denominators from U through U', with
            # the actual run of ones and the two designated successor peaks.
            data=[(U,P),(P,Q)]
            a0,a1=P,Q
            while a1<Uprime:
                data.append((a1,a1+a0))
                a0,a1=a1,a0+a1
            assert a1==Uprime
            data.append((Uprime,cases[i+1][2]))
            for mass in (D(0),realpow(P,t),D(".02")):
                probe_ks=(U,int(realpow(U,F(914,701))),P,
                          int(realpow(P,alpha)),Q,isqrt(Q*Uprime),Uprime)
                for k in probe_ks:
                    obtained=max(contribution(k,q,qp,mass) for q,qp in data)
                    Uterm=float(4-r)*log(U)
                    arithmetic=lambda q,n:2*(log(q)+log(n))-float(r+2)*log(k)
                    amp=max(0.,(log(float(mass))+log(k)+Uterm)/2) if mass else 0.
                    if k<=P:
                        proxy=max(-float(r)*log(P)+2*log(Q),arithmetic(U,P)+amp)
                        region=1
                    elif k<=Q:
                        proxy=max(float(2-r)*log(Q),arithmetic(P,Q))
                        region=2
                    else:
                        proxy=max(float(2-r)*log(k),float(4-r)*log(Uprime))
                        region=3
                    ratio=exp(obtained-proxy)
                    assert .5<=ratio<=5
                    rows.append({"current_pair":i+1,"k":k,"region":region,
                                 "t":float(mass),"formula_ratio":float(ratio)})
                for q,qp in data:
                    vals=[contribution(k,q,qp,mass) for k in (max(1,q-1),q,q+max(1,q//16),2*q)]
                    assert vals[0]==vals[1] and vals[1]>vals[2]>vals[3]
    return rows


def cluster():
    n=10**34
    root=isqrt(5*n*n)
    lo,hi=F(root-n,2*n),F(root+1-n,2*n)
    assert lo*lo+lo<1<hi*hi+hi
    # Exact theta (a tail of ones proxy) and precise finite sinc comparison.
    theta=F(987,1597)
    rows=[]
    for _,U,P,Q,pP,pQ in cf_cases():
        omega=(pQ+theta*pP)/(Q+theta*P)
        for a,ell in ((1,1),(1,0),(1,-1),(2,1),(2,2),(5,-3)):
            i=a*Q+ell*P
            nearest=(i*omega+F(1,2))//1
            delta=abs(i*omega-nearest)
            assert nearest==a*pQ+ell*pP
            assert delta==abs(ell-a*theta)/(Q+theta*P)
            if a==ell==1:
                assert delta**2<((ell+a*theta)/(Q+theta*P))**2/16
        small=(1-theta)/(Q+theta*P)
        # Since pi<22/7, sinc² in [1-y²/3,1] at this y.
        low_sinc_sq=1-(F(22,7)*small)**2/3
        normalized=(1+theta*F(P,Q))**2/(1-theta)**2
        rows.append({"P":P,"Q":Q,
                     "j_cluster_linear_factor_enclosure":
                     [float(normalized),float(normalized/low_sinc_sq)]})
    def w(j):
        x=[(j-lo)**2,(j-hi)**2]
        return 1/max(x),1/min(x)
    z=F(".22")
    def J(n,N):
        terms=[(-1)**k*(z/2)**(2*k+n)/(factorial(k)*factorial(k+n))
               for k in range(N+1)]
        bound=sum(terms)
        next_term=(z/2)**(2*(N+1)+n)/(factorial(N+1)*factorial(N+1+n))
        return (bound-next_term,bound) if N%2==0 else (bound,bound+next_term)
    lower=w(1)[0]*J(0,6)[0]+(w(0)[0]+w(2)[0])*J(1,6)[0]
    assert lower>w(1)[1]
    # Simple independent upper from Parseval; tails bounded by integral.
    upper_sq=sum(w(j)[1]**2 for j in range(-40,41))+2*F(1,3*39**3)
    assert upper_sq<F("7.5")**2
    return {"rows":rows,"pure_mode_upper":float(w(1)[1]),
            "three_row_lower":float(lower),"independent_upper":7.5}


def shift_arithmetic():
    samples=[]
    early_rounds_zero=[]
    for _,U,P,Q,_,_ in cf_cases():
        B=Q+P
        n_smooth=(B-U)//P
        L=n_smooth*(P-1)+U
        assert L==B-n_smooth and L>Q
        budget_c=F(1,100)
        for amp in (F(".08"), F(".04"), F(".01")):
            b0=round(budget_c*amp*B/(P+budget_c*amp))
            carrier=B-b0
            actual=F(P*b0,carrier)
            assert abs(actual-budget_c*amp)*carrier<=(P+budget_c*amp)/2
            if b0==0:
                early_rounds_zero.append({"P":P,"Q":Q,"cA":budget_c*amp})
                continue
            assert b0>0 and carrier>Q
            for x in (F(1,12),F(1,2),F(7,8)):
                affine=x-F(1,2)
                weak_h=x+F(b0,carrier)*affine
                smooth_h=x+affine/(P-1)
                assert carrier*weak_h==B*x-F(b0,2)
                assert L*smooth_h-(B*x-F(n_smooth,2))==F(U,P-1)*affine
                for n in (1,2,3,7):
                    assert (n*P-1)%P==P-1
                    assert (n*(P-1))%P!=0
                    assert n*(P-1)*smooth_h==n*P*x-F(n,2)
            samples.append({"P":P,"Q":Q,"target_amplitude":budget_c*amp,
                            "rounded_amplitude":actual,"weak_shift":b0,
                            "smooth_max_affine_phase_error":F(U,2*(P-1))})
    H,T=2,2**12
    for s in (6,7,8):
        for mu in (F(H**(s-1),T),F(1,H**3)):
            assert mu>=F(H**(s-1),T) and mu<=F(1,H**3)
            A=F(H**(s-2),T)/mu
            assert F(H**(s+1),T)<=A<=F(1,H)
    assert samples and early_rounds_zero
    return {"tested_positive_shifts":samples,"preasymptotic_zero_after_rounding":early_rounds_zero}


def total_degree_phase(U,V,a,b,N=7):
    # e^{a(z^U-z^-U)/2+b(z^V-z^-V)/2}, exact to total degree N.
    linear={U:a/2,-U:-a/2,V:b/2,-V:-b/2}
    coeff={0:F(1)}
    partials=[coeff.copy()]
    term=coeff.copy()
    for n in range(1,N+1):
        new={}
        for k,value in term.items():
            for l,g in linear.items():
                new[k+l]=new.get(k+l,F(0))+value*g/n
        term=new
        for k,entry in term.items():
            coeff[k]=coeff.get(k,F(0))+entry
        partials.append(coeff.copy())
    return coeff,partials


def two_modes():
    rows=[]
    for insert in (False,True):
        for V,U,P,Q,_,_ in cf_cases(insert)[:2]:
            S=U+V
            for k in (P,P+1,2*P-1,5*P):
                start=(k+S+P-1)//P
                candidates=[j*P for j in range(start,start+3)]
                eligible=[]
                for j in candidates:
                    L=j-S
                    if all((j-sign*L)%f for sign in (-1,1) for f in (U,V)):
                        eligible.append(j)
                assert eligible
                j=min(eligible)
                assert all((j-sign*(j-S))%f for sign in (-1,1) for f in (U,V))
                a,b=F(1,11),F(1,7)
                coeff,degree=total_degree_phase(U,V,a,b)
                assert degree[1].get(S,0)==0 and degree[2][S]==a*b/4
                tail=2*(a+b)**8/factorial(8)
                assert abs(coeff[S]-a*b/4)+tail < a*b/40
                # The actual real cosine introduces half amplitudes; the
                # opposite branch cannot reach this row at low degree.
                assert j+j-S not in coeff
                rows.append({"inserted_early_jump":insert,"U":U,"V":V,"P":P,"j":j,
                             "selected_column_ratio_to_ab_over_4":float(coeff[S]/(a*b/4)),
                             "absolute_series_tail_bound":float(tail)})
    return rows


def main():
    start, clock=datetime.now(timezone.utc),perf_counter()
    report={"powers":main_powers(),"finite_envelope":envelope_checks(),
            "cluster":cluster(),"shift_arithmetic":shift_arithmetic(),"two_mode_filters":two_modes()}
    report.update(start_utc=start.isoformat(),end_utc=datetime.now(timezone.utc).isoformat(),
                  elapsed_seconds=perf_counter()-clock,passed=True,development_rework=4,
                  source_sha256={name:sha256((SOURCE/name).read_bytes()).hexdigest() for name in SOURCES},
                  script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope="Finite continued fractions, exact rational phase and binary64 logarithmic envelope comparisons. "
                        "No KAM solver, fully certified exponentiation or proof of strict infinite supremum.")
    (HERE/"sol-independent-iii.json").write_text(json.dumps(report,default=str,
        ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("PASS",report["elapsed_seconds"])


if __name__=="__main__":
    main()

