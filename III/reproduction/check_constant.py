"""Exact rational certificate for the phase-cluster constant in Paper III.

Run with Python 3.10 or later, without -O. No inputs or output files.
"""
from fractions import Fraction
from functools import cache
from math import isqrt

F = Fraction
SCALE, PRINT = 10**19, 10**13
P = (F(1),) + tuple(F(n, 10**12) for n in (
    143448028467, 51256161620, 20837995044, 8773806673,
    3775588761, 1754410423, 560748476, 219431892,
    165777088, 182797579, 126531769, 66449652,
))
ROOT_SCALE = 10**32
ROOT_FLOOR = isqrt(5 * ROOT_SCALE**2)
TAU = (F(ROOT_FLOOR - ROOT_SCALE, 2 * ROOT_SCALE),
       F(ROOT_FLOOR + 1 - ROOT_SCALE, 2 * ROOT_SCALE))


def floor_scaled(x, scale=SCALE):
    return (x * scale) // 1


def ceil_scaled(x, scale=SCALE):
    return -floor_scaled(-x, scale)


@cache
def weight(j):
    """Outward enclosure of (j-tau)^(-2) on the fixed integer grid."""
    distances = [abs(j - endpoint) for endpoint in TAU]
    return (F(floor_scaled(1 / max(distances)**2), SCALE),
            F(ceil_scaled(1 / min(distances)**2), SCALE))


def pack(values, width):
    """Pack signed integer coefficients in a base of 256**width."""
    base = 256**width
    digits = bytearray()
    carry = 0
    for value in values:
        digit = value + carry
        carry = -int(digit < 0)
        digits.extend((digit - carry * base).to_bytes(width, "little"))
    return int.from_bytes(digits, "little") + carry * base**len(values)


def multiply(a, b):
    """Exact convolution by big-integer multiplication and centered digits."""
    count = len(a) + len(b) - 1
    bound = min(len(a), len(b)) * max(map(abs, a)) * max(map(abs, b))
    if not bound:
        return [0] * count
    width = (bound.bit_length() + 8) // 8
    base = 256**width
    assert 2 * bound < base
    mask = (1 << (8 * width * count)) - 1
    digits = ((pack(a, width) * pack(b, width)) & mask).to_bytes(width * count, "little")
    result = []
    carry = 0
    for k in range(0, len(digits), width):
        digit = int.from_bytes(digits[k:k+width], "little") + carry
        carry = int(digit >= base // 2)
        result.append(digit - carry * base)
    return result


def series(poly, zero, scalars):
    """Store coefficients on the fixed grid and track total Wiener error."""
    norm = F(sum(map(abs, poly)), SCALE)
    assert 0 < norm < 1 and scalars[0] == 1
    powers = [SCALE]
    offset = 0
    total = {0: SCALE}
    error = power_error = F(0)
    for coefficient in scalars[1:]:
        powers = [(v + SCALE // 2) // SCALE for v in multiply(powers, poly)]
        offset += zero
        rounding = F(len(powers), 2 * SCALE)
        power_error = norm * power_error + rounding
        error += abs(coefficient) * power_error + rounding
        numerator, denominator = coefficient.numerator, coefficient.denominator
        for k, value in enumerate(powers):
            # Exact nearest-integer rounding, with upward ties.
            term = (2 * numerator * value + denominator) // (2 * denominator)
            total[k - offset] = total.get(k - offset, 0) + term
    return total, norm, error


def lower_bound():
    """Feasible finite dual series from the sign-split reference."""
    labels = range(-512, 514)
    c1 = weight(1)[0]
    poly = [0 if j == 1 else (-1 if j <= 0 else 1)
            * floor_scaled(weight(j)[0] / c1) for j in labels]
    assert all(c1 * F(abs(a), SCALE) <= weight(j)[0]
               for j, a in zip(labels, poly))
    binomial = [F(1)]
    for n in range(1, 61):
        binomial.append(binomial[-1] * (F(3, 2) - n) / n)
    coeffs, norm, error = series(poly, 513, binomial)
    error += abs(binomial[-1]) * norm**61 / (1 - norm)
    squared = F(sum(value**2 for value in coeffs.values()), SCALE**2)
    assert norm < F(".658") and error < F("1.08e-13")
    assert squared < (2 - error)**2
    return c1 * (squared - 4 * error)


def graph(extension):
    """Lower comparison matrix for the signed edge form, with 0 and 1 fixed."""
    degree = len(P) - 1
    vertices = sorted(range(1 - degree - extension, degree + extension + 1),
                      key=lambda j: (abs(2*j - 1), j))
    assert set(vertices[:2]) == {0, 1}
    position = {j: i for i, j in enumerate(vertices[2:])}
    matrix = [[0] * len(position) for _ in position]
    edges = 0
    vertices.sort()
    for i, j in enumerate(vertices):
        for k in vertices[i+1:]:
            distance = k - j
            if distance > degree:
                break
            if (j, k) == (0, 1):
                continue
            if j <= 0 < k:
                edge = -ceil_scaled(P[distance] * weight(j)[1] * weight(k)[1])
            else:
                edge = floor_scaled(P[distance] * weight(j)[0] * weight(k)[0])
            for endpoint in (j, k):
                if endpoint in position:
                    a = position[endpoint]
                    matrix[a][a] += edge
            if j in position and k in position:
                a, b = position[j], position[k]
                matrix[a][b] -= edge
                matrix[b][a] -= edge
            edges += 1
    return matrix, edges


def pivots(matrix):
    """Exact Schur complements; stop at the first nonpositive pivot."""
    a = [list(map(F, row)) for row in matrix]
    values = []
    for k in range(len(a)):
        pivot = a[k][k]
        values.append(pivot / SCALE)
        if pivot <= 0:
            break
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                a[j][i] -= a[i][k] * a[j][k] / pivot
    return values


def sum_weight_upper(power):
    """Convex midpoint upper tail for each direction from |j|=769."""
    power2 = 2 * power
    partial = sum(weight(j)[1]**power for j in range(-768, 769))
    distances = (F(1537, 2) - TAU[1], F(1537, 2) + TAU[0])
    tail = sum(1 / ((power2 - 1) * d**(power2-1)) for d in distances)
    return F(ceil_scaled(partial + tail), SCALE)


def upper_square():
    """Upper bound via Cauchy–Schwarz with the positive weight p."""
    matrix, edges = graph(4)
    diagonal = pivots(matrix)
    assert edges == 305 and len(diagonal) == len(matrix) == 30
    assert min(diagonal) > F(".00000005646")

    wsum = sum_weight_upper(1)
    energy = sum_weight_upper(2)
    for n, p in enumerate(P[1:], 1):
        cross = sum(weight(j)[0] * weight(j+n)[0] for j in range(1-n, 1))
        energy += 2 * p * (2 * wsum / n**2 - 2 * cross)
    energy = F(ceil_scaled(energy), SCALE)

    half = [floor_scaled(p) for p in P[1:]]
    assert tuple(F(n, SCALE) for n in half) == P[1:]
    coeffs, norm, error = series(half[::-1] + [0] + half, len(half),
                                 [F((-1)**n) for n in range(57)])
    inverse = F(coeffs[0], SCALE) + error + norm**57 / (1 - norm)
    inverse = F(ceil_scaled(inverse), SCALE)
    assert energy <= F(804389778123760007, 16*10**15)
    assert inverse <= F(162931732673908487, 15625*10**13)
    return energy * inverse


def controls():
    test = multiply([-1, -2, 3], [4, 3, -5])
    assert test == [-4, -11, 11, 19, -15]
    assert multiply([0, 0], [999]) == [0, 0]
    # Removing the four extra vertices leaves a negative pivot. This
    # detects the tempting but invalid smaller positive comparison.
    truncated, _ = graph(0)
    assert pivots(truncated)[-1] < 0


def decimal(integer):
    whole, remainder = divmod(integer, PRINT)
    return f"{whole}.{remainder:013d}"


def main():
    assert TAU[0]**2 + TAU[0] < 1 < TAU[1]**2 + TAU[1]
    controls()
    lower = lower_bound()
    upper_squared = upper_square()
    lower_digit = floor_scaled(lower, PRINT)
    upper_digit = isqrt(floor_scaled(upper_squared, PRINT**2)) + 1
    assert F(lower_digit, PRINT) < lower
    assert F(upper_digit, PRINT)**2 > upper_squared
    wlo, whi = weight(1)
    ratio_lo = floor_scaled(F(lower_digit, PRINT) / whi, PRINT)
    ratio_hi = ceil_scaled(F(upper_digit, PRINT) / wlo, PRINT)
    assert (lower_digit, upper_digit) == (72398038333896, 72404591096114)
    assert (ratio_lo, ratio_hi) == (10562731440295, 10563687475419)
    print(f"{decimal(lower_digit)} < K < {decimal(upper_digit)}")
    print(f"{decimal(ratio_lo)} < K / phi^4 < {decimal(ratio_hi)}")
    print("Controls passed: signed convolution and negative pivot after graph truncation.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not run this certificate with Python -O.")
    main()

