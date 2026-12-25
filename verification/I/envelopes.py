"""Exact finite checks of the envelopes and the centered cubic difference."""
from fractions import Fraction as F


def cubic_difference():
    def A(x):
        return -x/(x-1)**2

    y = F(2)
    for n in range(4, 17):
        delta = F(1,2**n)
        x = 1+delta
        aq = A(x)
        centered = 2*A(y)-A(y*x)-A(y/x)
        odd = A(y/x)-A(y*x)
        assert abs(centered/delta**2) < 100
        assert abs(odd/delta) < 100
        assert abs(aq*centered) < 100
        # Deleting one shifted copy removes the centered cancellation.
        if n == 16:
            assert abs(centered/delta**2 - 26) < F(1,100)
            assert abs(odd/delta + 12) < F(1,100)
            assert abs(aq*(2*A(y)-A(y*x))) > 10**5
    print("PASS: 13 exact centered differences and one uncentered control.")


def convergent_denominators(digits):
    previous, current = 0, 1
    yield current
    for a in digits:
        previous, current = current, a*current+previous
        yield current


def rotation(digits):
    value = F(0)
    for a in reversed(digits):
        value = 1/(a+value)
    return value


def envelope_checks():
    cases = 0
    for digits in ([1]*17, [2]*9, [2,1,4,2,13,1,3,17,2]):
        omega = rotation(digits)
        convergents = sorted(set(q for q in convergent_denominators(digits)
                                 if q < omega.denominator and q <= 600))
        cutoff = min(600,omega.denominator-1)
        weights = {}
        for q in range(1, cutoff+1):
            x = q*omega
            distance = abs(x-round(x))
            weights[q] = 1/(q**4*distance**2)
        # These rational samples use distance to Z in place of the chord.
        for m in range(1,5):
            for t in (F(1,7),F(1,31),F(1,64),F(1,256)):
                best = {q: w*min(1,(t*q)**m) for q,w in weights.items()}
                taylor = max(t**m*q**(m-1)*w*min(1,t*q)
                             for q,w in weights.items())
                tail = max((t**m*q**(m-1)*w for q,w in weights.items()
                            if t*q>1),default=0)
                assert max(best.values()) == max(best[q] for q in convergents)
                assert taylor == max(t*max(best.values()),tail)
                cases += 1

    # Abstract bounded K_q model: the high-frequency plateau in M_m
    # cannot replace the high power in the Taylor envelope.
    t, q, m = F(1,16), 128, 3
    best = t*min(1,(t*q)**m)
    taylor = t**m*q**(m-1)*min(1,t*q)
    assert taylor/best == 64
    print(f"PASS: {cases} exact finite envelope splits and convergent maxima.")
    print("PASS: substituting the best envelope for the Taylor profile loses a factor 64.")


if __name__ == "__main__":
    cubic_difference()
    envelope_checks()

