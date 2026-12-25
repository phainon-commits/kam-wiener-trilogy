"""Display coordinates for the Chinese guide, Figure on page 10.
This is a double-precision diagnostic. See check_transition.py for bounds.
The curve is restricted to T in [20,40] where the scalar reduction applies.
"""
from math import pi, sqrt, sin, fsum
from cmath import exp as cexp

tau = (sqrt(5)-1)/2
w = lambda n: 1/(n-tau)**2
W = w(1)
critical = 4*pi*W/(w(0)+w(2))

# By the Fourier integral for J_n, at z <= .35 the first 23 modes
# already suffice for plotting. Accumulate the kernel before quadrature.
grid = []
for i in range(192):
    theta = i*2*pi/192
    kernel = W + sum((w(1+n)+w(1-n))*cexp(-1j*n*theta) for n in range(1,24))
    grid.append((sin(theta), kernel/192))

def value_and_slope(T, z):
    a = 1-2*pi*z/T
    b = [u*cexp(1j*z*v) for v,u in grid]
    y = fsum(c.real for c in b)
    dy = -fsum(c.imag*v for c,(v,u) in zip(b,grid))
    return (a*y, a*dy-2*pi/T*y)

def profile(T):
    if T <= critical:
        return 0., W
    lo, hi = 0., .35
    for _ in range(48):
        z = (lo+hi)*.5
        if value_and_slope(T,z)[1] > 0:
            lo = z
        else:
            hi = z
    z = (lo+hi)*.5
    return z, value_and_slope(T,z)[0]

if __name__ == "__main__":
    print("T,amplitude_z,C,1000*(C/W-1)")
    for t in [20,25,critical]+[27.5+i*.25 for i in range(51)]:
        z, c = profile(t)
        print(f"{t:.9f},{z:.12f},{c:.12f},{1000*(c/W-1):.10f}")
