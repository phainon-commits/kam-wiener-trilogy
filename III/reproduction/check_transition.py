"""Check arithmetic and a scalar Bessel diagnostic for Paper III.

Exact Fraction tests certify strict inequalities. Floating roots and Fourier
quadrature independently cross-check the finite scalar profile.
"""
from fractions import Fraction as F
from math import cos, factorial, fsum, pi, sin, sqrt


def arctan_bounds(inverse):
    terms = [(-1)**j * F(1, (2*j + 1)*inverse**(2*j + 1)) for j in range(20)]
    lower = sum(terms)
    return lower, lower + F(1, 41*inverse**41)


def exact_checks():
    tau_lo, tau_hi = F("0.6180339887498948"), F("0.6180339887498949")
    assert tau_lo**2 + tau_lo < 1 < tau_hi**2 + tau_hi
    five_lo, five_hi = arctan_bounds(5)
    big_lo, big_hi = arctan_bounds(239)
    pi_lo, pi_hi = 16*five_lo - 4*big_hi, 16*five_hi - 4*big_lo

    def weights(n):
        near, far = sorted((abs(n-tau_lo), abs(n-tau_hi)))
        return 1/far**2, 1/near**2

    table = {n: weights(n) for n in range(-32, 33)}
    lower, upper = table[1]
    rest = sum(hi**2 for n, (_, hi) in table.items() if n != 1) + F(2, 3*32**3)
    total = sum(hi for _, hi in table.values()) + F(2, 32)
    # For |n|>32 each denominator exceeds |n|-1. Add the first
    # rectangle to the integral remainder for the two decreasing tails.
    rest += F(2, 32**4)
    total += F(2, 32**2)
    assert rest < F("2.75")**2 < 9 and total < 12
    profile_total = upper + table[0][1] + table[-1][1] + 1/(1+tau_lo) + table[2][1] + 1/(2-tau_hi)
    profile_rest = table[0][1]**2 + table[2][1]*(12-lower-table[0][0])
    assert profile_total < 12 and profile_rest < 9
    assert rest < lower**2/4  # all competitive carriers have |b-1|<2z
    assert 40*F("2.75") < 128*2*pi_lo*F("1.414")*lower
    assert F("1.414")**2 < 2
    assert 40*(1-lower/F("7.241"))/(2*pi_lo) < F(".35")

    a_lo, a_hi = ((table[0][j] + table[2][j])/2 for j in (0, 1))
    q_lo, q_hi = ((table[-1][j] + table[3][j])/8 for j in (0, 1))
    d_lo = lower/4 - q_hi + a_lo**2/upper
    d_hi = upper/4 - q_lo + a_hi**2/lower
    tc_lo, tc_hi = 2*pi_lo*lower/a_hi, 2*pi_hi*upper/a_lo
    k_lo, k_hi = a_lo**2/(4*d_hi), a_hi**2/(4*d_lo)
    assert F("6.85410196") < lower < upper < F("6.85410197")
    assert F("27.41598781") < tc_lo < tc_hi < F("27.41598783")
    assert F(".3078575") < k_lo < k_hi < F(".3078577")
    assert -5*lower/16 + (total-lower-2*a_lo)/2 < 0
    assert -5*lower/16 + (12-lower-2*a_lo)/2 < 0

    r = F("5.01")
    s = r+2
    degree = 1/(s+2)
    approximation = 3*degree
    budget = 1-(s-1)*degree
    assert approximation == budget == F(300,901)
    cutoff_error = F(".0001")*approximation
    assert cutoff_error > F(".0000002")
    assert r-3*F("1.72")+F(".0001") == -F(".1499")
    assert (12-lower)/lower < 1 and degree < 1/s
    print(f"Large-T exponent: {approximation}; at T=P^.0001: {cutoff_error}")

    for name, lo, hi in (("W", lower, upper), ("Tc", tc_lo, tc_hi),
                         ("D", d_lo, d_hi), ("coefficient", k_lo, k_hi)):
        print(f"{name}: [{float(lo):.12f}, {float(hi):.12f}] (rounded display)")
    print(f"R1^2 <= {float(rest):.10f}, total weight <= {float(total):.10f} (rounded display)")



def transition_powers():
    """Check the short-window and cost-split exponents in base P."""
    r, q = F("5.01"), F("1.72")
    small_T, t, window, modes = map(F, (".0001", "-.1499", ".04", ".001"))
    assert F(".8") < 1+modes < F("1.1") < q
    assert 2*(1+q)-F("1.1")*(r+2) > q*(2-r)
    # The shell factor first grows as S^(7-r), then decays as S^(3-r).
    assert 7-r > 0 > 3-r
    cubic = (7-r)/2+t
    remainder = q+cubic-3+3*window
    assert cubic == F(".8451") and remainder-3*window == -F(".4349")
    assert max(modes-window/4, modes-window, modes+remainder) == -F(".009")
    assert max(small_T-r*modes, t+q*(3-r)) == -F(".00491")
    assert max(2*t+q+2-F(".8")*r, t+small_T) == -F(".1498")
    off_lattice = modes+q+t+2-F(".8")*r
    high_multiples = small_T-(r+1)*modes
    spread = modes+F(".006")*r+F(".005")+t
    assert off_lattice == -F(".4369") and high_multiples == -F(".00591")
    assert spread == -F(".11384") and 2*small_T-modes == -F(".0008")
    assert modes-F(".005") < 0
    # Near-spacing requires two windows of half-width P^(.001-.005)
    # in units of P, so the overlap risk decays with this last power.
    worst_error = max(-F(".009"), -F(".0048"), -F(".0008"), -modes)
    assert worst_error < -F(".0005")
    # An additive absolute error in the phase cost does not imply a
    # small relative budget error when T can tend to zero faster.
    assert -F(".0005") - (-1) > 0
    print("Short window: cubic .8451; total error -.009; tail -.00491; Jacobi -.1498.")

 

def realization_checks():
    r, q = F("5.01"), F("1.72")
    assert 2*q+3-r-2 == -F(".57")
    assert q*(3-r) < -F(".68") and 3*q-r-F(".004") == F(".146")
    assert (r+1)*F(".00001")-F(".0001") == -F(".0000399")
    assert -3*F(".00001") == -F(".00003")

    d, eps, b = F(".281"), F(".00002"), F(".0001")
    n = b+1-d
    low_force = n-q+d*(r-2)+10*eps
    force_tail = low_force+16*eps+(d-F(".8"))*(23-r)
    assert n-q+1 == -F(".0009")
    assert n+d-q+24*eps < 0
    assert low_force < -F(".1548") and force_tail < -8
    assert low_force+F(".15") < -F(".0048")

    # Exact floor/ceiling and phase identity in cycles on the linear region.
    for P, Q, D in ((31, 127, 5), (41, 201, 7), (100, 1000, 20)):
        for shift in range(-5, 0):
            n = (-shift*P+D-1)//D
            L = Q+shift*P+n*D
            assert Q <= L < Q+D
            for x in (F("1/7"), F("1/3"), F("3/5"), F("17/19")):
                u = D*x-(D*x).__floor__()
                if u == 0:
                    continue
                v = -F(n,L)*(u-F(1,2))
                residual = L*(x+v)-(Q+shift*P)*x-F(n,2)
                assert residual.denominator == 1
    # If -bP is not a multiple of D, floor can expose the carrier.
    assert 127-31+(31//5)*5 < 127
    print("Realization: powers, fifteen integer shifts and a floor negative control.")


def bessel(n, z):
    if n < 0:
        return (-1)**n * bessel(-n, z)
    return fsum((-1)**j*(z/2)**(n+2*j)/(factorial(j)*factorial(n+j))
                for j in range(14))


def scalar_checks():
    tau = (sqrt(5)-1)/2
    def weight(n):
        return (n-tau)**-2

    W = weight(1)
    a = (weight(0)+weight(2))/2
    D = W/4-(weight(-1)+weight(3))/8+a*a/W
    tc = 2*pi*W/a

    def B(z, derivative=False):
        def coefficient(n):
            return (bessel(n-1,z)-bessel(n+1,z))/2 if derivative else bessel(n,z)
        return W*coefficient(0)+fsum((weight(1-n)+weight(1+n))*coefficient(n)
                                   for n in range(1,17))

    def best(T):
        def slope(z):
            return (1-2*pi*z/T)*B(z, True)-2*pi*B(z)/T
        if slope(0) <= 1e-14:
            return 0., W
        lo, hi = 0., min(.35, T/(2*pi))
        assert slope(hi) < 0
        for _ in range(45):
            z = (lo+hi)/2
            if slope(z) > 0:
                lo = z
            else:
                hi = z
        z = (lo+hi)/2
        return z, (1-2*pi*z/T)*B(z)

    print("T                  optimizer z          profile")
    for T in (1, 20, tc*.999, tc, tc*1.0001, 30, 35, 40):
        z, value = best(T)
        assert (z == 0) == (T <= tc)
        assert (value > W) == (T > tc)
        for j in range(101):
            x = min(.35, T/(2*pi))*j/100
            assert value >= (1-2*pi*x/T)*B(x)-2e-14
        # Check the signed Fourier coefficients by periodic quadrature.
        for n in range(-5,6):
            direct = fsum(cos(z*sin(2*pi*j/128)-2*pi*n*j/128)
                          for j in range(128))/128
            assert abs(direct-bessel(n,z)) < 3e-15
        print(f"{T:13.8f} {z:20.12f} {value:20.12f}")

    eps = 1e-4
    _, value = best(tc*(1+eps))
    coefficient = (value-W)/eps**2
    assert abs(coefficient-a*a/(4*D)) < 1e-3
    assert abs(coefficient-a*a/(2*D)) > .25
    assert a-pi*W/20 > 0 > a-2*pi*W/20  # missing budget factor 2 opens too early
    print("PASS: budget factor and doubled opening coefficient negative controls.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python -O.")
    exact_checks()
    transition_powers()
    realization_checks()
    scalar_checks()

