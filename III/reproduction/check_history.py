"""Exact power and congruence checks for Paper III's four-lift construction.

This is a finite arithmetic certificate. It does not run an invariant-circle solver.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from math import floor, gcd
import json


@dataclass(frozen=True)
class Profile:
    size: F
    frequency: F
    shift: F

    def force(self, r):
        return self.size - 2*self.shift + r*self.frequency

    def slope_difference(self):
        return self.size + self.frequency - self.shift


def check_powers():
    r = F("5.01")
    alpha = F(26543, 17525)
    l0 = 2*alpha - 3
    mu, d = F(".0025"), F(".6625")
    a = (l0 + mu)/2
    eps = F(".018")
    chi = eps - a
    sL, p, e = 3+l0, d/2, 1-mu
    t, phase = F("-.008"), F(0)
    fast_force_target = t-r
    checks = {}

    def below(name, exponent, target=phase):
        assert exponent < target, (name, exponent, target)
        checks[name] = {"exponent": exponent, "target": target, "margin": target-exponent}

    # History, type and tuning before building any smooth profiles.
    below("B to D is quadratic; D to E is no worse", e-2*d)
    below("E before U", e-1)
    below("many periods of Y within one D-cell", d+mu-1)
    below("R_D local centers remain well inside the chart", mu-1+d)
    below("cB", mu-1+p)
    below("lambda", chi-1)
    below("kappa", d-1-mu-chi)
    below("M spacing relative to K2", chi-(l0-mu)/2)
    assert a+chi == eps and 2*a-l0 == mu
    assert 2*(1+F("1.72"))-(r+2)*alpha == F("1.72")*(2-r)
    delta = (alpha-F("1.509"))/2
    assert delta == F(3911,1402000)
    assert (2-r)*F("1.72")+t/2+delta == F(-36300657,7010000)

    rows = {
        "fB": Profile(-a-e-p,p,d),
        "pure height": Profile(2*d-sL,p,d),
        "fD": Profile(-a-2*d,d,e),
        "mixed height": Profile(d+p-sL,d,d),
        "outer cubic": Profile(-2*a-3*d,d,d),
        "p1 switch": Profile(-sL,d,d),
    }
    for name, row in rows.items():
        below(name+" full slow force",row.force(r),t)
        below(name+" contributes a small lift slope",row.size+row.frequency)
        below(name+" T'' stays bounded",row.size+2*row.frequency)

    for name in ("fB","pure height"):
        row=rows[name]
        below(name+" inverse change B to D",
              row.size-2*row.shift+row.frequency+rows["fD"].size+r*d,t)
    # Merged fast switch scales have the highest frequency U, but
    # translations in D,E,U are bounded by U^(-e), not U^(-d).
    fast_switch = Profile(2*mu-sL, F(1), e)
    below("merged cubic and switch, physical force", fast_switch.force(r),t)
    below("merged cubic and switch, raw second difference",
          fast_switch.size-2*fast_switch.shift,fast_force_target)
    below("old split cubic, raw second difference",mu-sL-2*e,fast_force_target)
    misplaced = r-sL-2*d
    assert misplaced > t

    d_edge = -3-eps
    edge_sum = -5-eps
    assert edge_sum == fast_force_target
    corrections = {}
    for j in ("fD","fB"):
        row=rows[j]
        correction=d_edge+row.frequency+row.shift+row.size
        main=correction-2*row.shift
        assert main==row.slope_difference()+d_edge
        assert main>fast_force_target
        errors={
            "pure third shift":correction-3*row.shift,
            "slow-fast cross":correction-row.shift-2,
            "lift argument shift":correction+row.frequency+d_edge,
        }
        for name,value in errors.items():
            below(j+" "+name,value,fast_force_target)
        corrections[j]={"size":correction,"main":main,"errors":errors}

    # Propagate the exact leading signed cancellation through T(W).
    first_residual=max(edge_sum, fast_switch.size-e,
                       *(corrections[j]["size"]-rows[j].shift for j in corrections))
    sum_edge=max(edge_sum,fast_switch.size-2*e,*(x["main"] for x in corrections.values()))
    tprime=max(row.size+row.frequency for row in rows.values())
    wshift=max(fast_switch.size,*(x["size"] for x in corrections.values()))
    slope_main=max(rows[j].slope_difference() for j in corrections)
    slope_error=max(
        wshift,
        *(rows[j].size+rows[j].frequency-2*rows[j].shift for j in corrections),
        *(row.slope_difference() for name,row in rows.items() if name not in corrections),
    )
    edge_errors={
        "outer slope times sum":tprime+sum_edge,
        "outer slope difference times first residual":slope_main+first_residual,
        "slope Taylor error times fast edge":slope_error+d_edge,
        "square of fast edge":2*d_edge,
    }
    for name,value in edge_errors.items():
        below(name,value,fast_force_target)
    below("W-z permits inverse and masking",1+wshift)
    below("T(W)-T(z) phase after linear W shift",sL+tprime+wshift)
    below("R_B phase alone is small",sL+corrections["fB"]["size"])
    assert sL+corrections["fD"]["size"]>0

    # Keep the two independent small errors in the cubic comparison,
    # and the two errors in cancelling the D correction with its cubic.
    c3 = d-1-mu-chi-2*a
    below("D cubic cancellation, chart center drift",sL+c3+mu-2-d)
    below("D cubic cancellation, fast Taylor remainder",sL+c3-a-2*d-2)
    below("exponential remainder, changed argument",sL-3*a-1-3*d)
    below("exponential remainder, retaining 1-lambda",sL+(chi-1)-3*a-4*d)
    between_centers=d-2-chi
    below("cubic center shift, first component",sL-2*a+between_centers-1-d)
    below("cubic center shift, second component",sL-2*a+between_centers+chi-1-2*d)
    below("integer rounding of L in cubic coefficient",2-3*d-l0-mu)
    wrong_drop_lambda=sL+(chi-1)-2*a-3*d
    assert wrong_drop_lambda>0
    below("cell translation to common fast coordinate",chi-d)

    # Both stationary-phase parameters grow; their contribution matches
    # the recovery amplification as an exponent in U, not in P.
    below("inverse stationary parameter",-(sL-eps-1))
    below("inverse number of stationary rows",-(sL-eps-2))
    assert (sL-eps+1)/2-2==2*delta
    below("rowwise stationary-phase error relative to principal",
          -(sL-eps-1)/2)
    below("projection via original shell estimate",t+1+(F("4.5")-r)*sL-1)
    assert (F("4.5")-r)*sL < -sL/2
    projection=F(3,2)*alpha-F(1,2)-F("5.1812")+delta
    below("projection via Paper II actual physical upper bound in P",projection,F("-3.40"))
    below("quiet versus loud one-pair upper comparison in P",F(".43")+alpha+t/2-2)

    return {"parameters":{"l0":l0,"mu":mu,"d":d,"a":a,"chi":chi,"sL":sL,"e":e},
            "corrections":corrections,"edge_errors":edge_errors,"checks":checks,
            "controls":{"bad_B_mask_slower_force_power":misplaced,
                       "discarded_lambda_wrong_error":wrong_drop_lambda,
                       "R_D_phase_if_not_cancelled":sL+corrections["fD"]["size"],
                       "R_B_force_if_not_cancelled":corrections["fB"]["main"]}}


def frac(x):
    return x-floor(x)


def integral(x):
    return F(x).denominator == 1


def word_matrix(length):
    m,m1,h,h1=1,0,0,1
    for _ in range(length):
        m,m1,h,h1=m+h,m1+h1,m,m1
    return m,m1,h,h1


def check_congruences():
    counts=dict(cells=0, chart_cells=0, both_determinant_signs=0, cubic_m_divisible_by_3=0,
                wrong_small_K2=0, wrapped_B_chart=0, wrong_sigma=0,
                wrong_E_residue=0)
    signs=set()
    for B,Bprevious in ((3,2),(5,3),(8,5),(13,8)):
        assert gcd(B,Bprevious)==1
        D=B*B+Bprevious
        E=4*D+B
        for length in (2,3,4,5,6):
            m,m1,h,h1=word_matrix(length)
            sigma=m*h1-h*m1
            signs.add(sigma)
            assert abs(sigma)==1 and m1<=m
            U,V=m*E+m1*D,h*E+h1*D
            P=U*U+V
            assert F(V,U)==F(h,m)+F(sigma*D,m*U)
            for H in (2,5):
                M=V+H*U
                c=F(H*m+h,M)
                assert M==(H*m+h)*E+(H*m1+h1)*D
                assert m*M-(H*m+h)*U==sigma*D
                assert P-M==U*(U-H)
                for ell in range(D):
                    theta=frac(F(B*ell,D))
                    assert theta==frac(F(E*ell,D))
                    n_center=m*floor(F(E*ell,D))+m1*ell
                    center=F(ell,D)-c*theta
                    assert integral(M*center)
                    drift=F(sigma*D,M)*theta
                    assert U*center-n_center==drift
                    if theta:
                        assert U*center-n_center!=-drift
                        counts["wrong_sigma"]+=1
                    if ell and frac(F((E+1)*ell,D))!=theta:
                        counts["wrong_E_residue"]+=1
                    assert integral(D*D*theta*theta)
                    for n in (floor(F(ell*U,D))+1,floor(F(ell*U,D))+2):
                        x=F(n,U)+F(1,3*U)
                        X=F(n,U)-center
                        X0=F(n-n_center,U)
                        assert X0-X==drift/U
                        fast=F(1,3)+F(M,P)*U*X
                        assert integral(P*(x-fast/U))
                        assert P*(x-fast/U)==F((P-M)*n,U)+M*center
                        d_tail=n-n_center
                        tau=F(D,M)*theta
                        raw=(d_tail-sigma*tau)**2-tau*tau
                        assert M*raw==M*d_tail*d_tail-2*d_tail*sigma*D*theta
                        assert integral(M*raw)
                        if not integral(raw):
                            counts["wrong_small_K2"]+=1
                        cube_index=(n-m1*ell)%m
                        assert integral(F(cube_index**3-d_tail**3,m))
                        if m%3==0:
                            counts["cubic_m_divisible_by_3"]+=1
                        y=D*x-ell
                        if 0<=y<1:
                            assert E*x+F(m1,m)*y-F(1,3*m)==F(n-m1*ell,m)
                            if theta+F(B,D)*y < 1:
                                w=frac(B*x)
                                assert w==theta+F(B,D)*y
                                q=F(y,D)
                                assert (q+c*theta)**2==(1-c*B)*q*q+c/B*w*w+(c*c-c/B)*theta*theta
                                counts["chart_cells"]+=1
                            else:
                                assert frac(B*x)!=theta+F(B,D)*y
                                counts["wrapped_B_chart"]+=1
                        counts["cells"]+=1

                # Tuning identity uses quantities exactly rather than
                # assuming that the nearest integer multiple equals L*.
                lam=F(M,P)
                kappa=F(1,100)
                K2=3*M
                star=2*U*m*K2*K2*(1+kappa)/(3*(1-lam))
                L=P*floor(star/P+F(1,2))
                b=2*U*U*K2/(L*(1-lam))
                K3=L*(1-lam)*b*b/(6*U**3)
                assert K3*(1+kappa)==star/(m*L)
                assert abs(K3*(1+kappa)-F(1,m))<=F(P,2*m*L)
                assert lam>0 and lam<1
    assert signs=={-1,1}
    counts["both_determinant_signs"]=len(signs)
    assert all(counts.values()),counts
    return counts


def alternating_characters():
    """Check the four-term alternating identity as a cyclic-character sum."""
    def character_sum(points):
        vector = [0]*32
        for exponent, sign in points:
            vector[exponent % len(vector)] += sign
        return vector

    cases = cancellations = 0
    for phase0 in (0, 3, 31):
        for jump in (0, 1, 5):
            phase1 = phase0+jump
            for mask0, mask1 in ((0,0),(1,1),(7,3),(0,3),(5,0)):
                alternating = character_sum((
                    (phase0,1),(phase0+mask0,-1),
                    (phase1,-1),(phase1+mask1,1)))
                bracket = character_sum((
                    (0,1),(mask0,-1),(jump,-1),(jump+mask1,1)))
                assert alternating == bracket[-phase0:] + bracket[:-phase0]
                if jump==0 and mask0==mask1:
                    assert not any(alternating)
                    cancellations += 1
                cases += 1
    assert cases == 45 and cancellations == 6
    return {"formal_character_tests":cases,"zero_switch_cancellations":cancellations}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--json",action="store_true",help="print all exact powers as rational strings")
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit("Do not run this certificate with Python -O.")
    result=check_powers()
    counts=check_congruences()
    result["integer_checks"]=counts
    result["alternating_characters"]=alternating_characters()
    if args.json:
        print(json.dumps(result,default=str,indent=2))
    else:
        gaps=sorted((row["margin"],name) for name,row in result["checks"].items())
        print(f"PASS: {len(gaps)} strict power checks and {counts['cells']} integer cells.")
        for margin,name in gaps[:6]:
            print(f"  {name}: margin {margin} ({float(margin):.10f})")
        print("Negative controls: misplaced mask, both omitted force cancellations, "
              "omitted lambda term, wrong K2, sigma, E residue and wrapped chart.")
        print("PASS: 45 formal four-character identities.")
        print(f"Finite character controls: {counts['cubic_m_divisible_by_3']} "
              "cells with m divisible by 3.")


if __name__=="__main__":
    main()

