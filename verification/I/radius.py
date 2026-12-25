"""Finite spectral and mixed-coefficient diagnostics for the radius estimate."""
from collections import defaultdict
from datetime import datetime, timezone
from math import comb, factorial, pi, sin, sqrt, expm1
import json
from time import perf_counter

start = datetime.now(timezone.utc)
clock = perf_counter()
rotations = [(sqrt(5)-1)/2, sqrt(2)-1, (1+sqrt(2)*1.e-6)/17]
radii = [1/4096, 1/512, 1/61, 1/17, 1/7]
tests = defaultdict(int)
peaks = defaultdict(float)
for omega in rotations:
    qs = range(1, 1025)
    inv = {q: 1/(4*sin(pi*q*omega)**2) for q in qs}
    for tau in (1, 1.5, 2):
        H = {q: a*q**(-2*tau) for q,a in inv.items()}
        for t in radii:
            D = max(H[q]*min(1,t*q) for q in qs)
            P = max(H[q]*(-expm1(-t*q)) for q in qs)
            M = max(2*H[q]*sin(pi*min(q*t,.5)) for q in qs)
            assert (1-1e-12)*(-expm1(-1))*D <= P <= D*(1+1e-12)
            assert (2-1e-11)*D <= M <= (2*pi+1e-11)*D
            # Find a shift independent of the maximizing envelope mode, by scanning
            # all possible first maxima of the single-mode curves and the endpoint.
            shifts = {min(t, .5/q) for q in qs}
            scan = max(max(2*H[q]*abs(sin(pi*q*a)) for q in qs) for a in shifts)
            assert abs(M-scan) <= 1e-11*M
            tests['diagonal_moduli'] += 1
            for K in (3, 8, 21, 64, 137, 512, 1024):
                ratio = 2*sum(inv[q] for q in range(1,K+1))/(D*(K**(2*tau)+K**(2*tau-1)/t))
                assert ratio < 20
                peaks['spacing_ratio_max'] = max(peaks['spacing_ratio_max'],ratio)
                tests['circle_spacing'] += 1
        if omega == rotations[-1] and tau == 2:
            t=1/17
            M=max(2*H[q]*sin(pi*min(q*t,.5)) for q in qs)
            fixed=max(2*H[q]*abs(sin(pi*q*t)) for q in qs)
            assert fixed/M < .001
            peaks['one_shift_over_translation_modulus_negative_control'] = fixed/M
            tests['fixed_shift_negative_control'] += 1

# Direct Fourier composition of a cos(x)+b cos(px), both signs included.
# Retain at most one high input b. For [a^m b] at k=p+m all omitted
# powers of b are irrelevant. q^{-r} and the output weight multiply
# all terms equally and are omitted from both measured sides.
def multiply(lhs,rhs,max_a):
    out=defaultdict(complex)
    for (a,b,k),v in lhs.items():
        for (c,d,l),w in rhs.items():
            if a+c <= max_a and b+d <= 1:
                out[a+c,b+d,k+l] += v*w
    return out

def mixed(omega,m,q):
    p = q-m
    u = {}
    for degree in range(1,m+2):
        force=defaultdict(complex)
        for aa,bb,freq in ((1,0,1),(0,1,p)):
            for sign in (-1,1):
                k=sign*freq
                power={(0,0,0): 1}
                for j in range(degree):
                    factor=.5*(2j*pi*k)**j/factorial(j)
                    for (a,b,l),v in power.items():
                        if a+b+1==degree and a+aa<=m and b+bb<=1:
                            force[a+aa,b+bb,k+l] += factor*v
                    if j+1<degree:
                        power=multiply(power,u,m)
        for (a,b,k),v in force.items():
            if k:
                u[a,b,k] = -v/(4*sin(pi*k*omega)**2)
    star_sign=(-1)**(m+1)*(1j)**m
    star_magnitude=(2*pi*p)**m/(2**(m+1)*factorial(m)*(4*sin(pi*omega)**2)**m*(4*sin(pi*q*omega)**2))
    ratio=u[m,1,q]/(star_sign*star_magnitude)
    assert abs(ratio.imag)<1e-10*max(1,abs(ratio.real))
    assert ratio.real>=1-1e-10
    return ratio.real

ratios=[mixed(omega,m,q) for omega in rotations[:2] for m in (2,3,4) for q in (11,17,34,55)]
tests['mixed_signed_fourier_recurrence']=len(ratios)
peaks['min_full_coefficient_over_star']=min(ratios)
# Exact integer finite-difference moments.
for m in (2,3,4):
    for a in range(m+2):
        for b in (0,1,2):
            value=sum((-1)**(m-i)*comb(m,i)*i**a for i in range(m+1))*(1**b-0**b)
            # Number of onto functions from an a-set to an m-set, via
            # Stirling's independent recurrence, with the b filter applied.
            partitions = [1] + [0]*m
            for _ in range(a):
                partitions = [0] + [j*partitions[j]+partitions[j-1] for j in range(1,m+1)]
            expected = factorial(m)*partitions[m] if b else 0
            assert value==expected
            tests['integer_difference_moments']+=1
result = dict(start=start.isoformat(),end=datetime.now(timezone.utc).isoformat(),seconds=perf_counter()-clock,
              tests=dict(tests),metrics=dict(peaks),failed=0,scope="Finite diagnostics only. No simulation of the nonlinear worst-case supremum or proof of all frequencies.")
print(json.dumps(result,indent=2))