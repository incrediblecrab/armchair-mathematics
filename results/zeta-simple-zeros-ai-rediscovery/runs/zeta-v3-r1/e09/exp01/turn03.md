```python
from math import factorial
from fractions import Fraction
from mpmath import mp, iv
from sympy import bernoulli

mp.dps, iv.dps = 28, 28
D, L, p = 10**6, 128, 10
logs = [iv.log(n) for n in range(1, L + 1)]
coeff = []
for k in range(1, p + 1):
    b = Fraction(bernoulli(2*k)) / factorial(2*k)
    coeff.append(iv.mpf(b.numerator) / b.denominator)

def box(a, b):
    return iv.mpf([a, b]) / D

def theta(t):
    x, y = iv.mpf(1)/4, t/2
    r2 = x*x + y*y
    main = y*(iv.log(r2)/2 - 1 - iv.log(iv.pi))
    main += (x - iv.mpf(1)/2)*iv.atan2(y, x) - y/(12*r2)
    # Stirling through 1/(12z): the next term has modulus <= 1/(360 y^3).
    # Its periodic-B4 remainder is <= (1/120) int_0^inf (u^2+y^2)^(-2) du.
    return main + iv.mpf([-1, 1])/y**3

def horizontal(t):
    assert t > 270 and t < 300
    phases = [iv.mpc(iv.cos(t*v), -iv.sin(t*v)) for v in logs]
    # Euler-Maclaurin remainder: sup |B_20({x})|/20! < 4/(2*pi)^20.
    # |s+j| < 320, j < 20; L^(1-sigma) < 12; sigma+19 > 19.
    err = 4*iv.mpf(12)/19 * (iv.mpf(320)/(6*L))**20
    pad = iv.mpf([-1, 1])*err
    def zeta(w):
        s = iv.mpc(w, t)
        terms = [iv.exp(-w*v)*u for v, u in zip(logs, phases)]
        tail = L/(s-1) + iv.mpf(1)/2
        rising = s/L
        for k, c in enumerate(coeff, 1):
            tail += c*rising
            if k < p:
                rising *= ((s+(2*k-1))/L)*((s+2*k)/L)
        return sum(terms[:-1]) + terms[-1]*tail + iv.mpc(pad, pad)
    return zeta

def gram(n):
    a = int(mp.floor(D*mp.grampoint(n)))
    lo, hi = a-2, a+2
    assert theta(box(lo, lo)) < n*iv.pi
    assert theta(box(hi, hi)) > n*iv.pi
    return lo, hi

def gram_arg(g):
    zeta = horizontal(box(*g))
    scale = 2**20
    # Cover the path from 2+it to 1/2+it by open argument half-planes.
    # Their centers, in quarter-turn units, lift the continuous argument.
    def cover(a, b):
        v = zeta(iv.mpf([a, b])/scale)
        for axis, projection in enumerate((v.real, v.imag, -v.real, -v.imag)):
            if projection > 0:
                yield axis
                return
        c = (a+b)//2
        assert a < c < b
        yield from cover(c, b)
        yield from cover(a, c)
    lift = 0  # Re zeta(2+iu)>0 along the entire initial vertical segment
    for axis in cover(scale//2, 2*scale):
        step = (axis-lift+2) % 4 - 2
        assert abs(step) <= 1
        lift += step
    # At an exact Gram point zeta is real; the last half-plane fixes its lift.
    assert lift % 2 == 0
    return lift//2

def hardy_sign(a):
    t = box(a, a)
    v = horizontal(t)(iv.mpf(1)/2)
    u = theta(t)
    h = iv.cos(u)*v.real - iv.sin(u)*v.imag
    assert h > 0 or h < 0
    return 1 if h > 0 else -1

indices = range(124, 129)
G = [gram(n) for n in indices]
arg_pi = [gram_arg(g) for g in G]
# Riemann-von Mangoldt at the two outer endpoints gives the total budget.
budget = indices[-1] - indices[0] + arg_pi[-1] - arg_pi[0]
brackets = []
for k in range(126, 130):
    # Floating-point zero finder only proposes endpoints; it certifies nothing.
    a = int(mp.floor(D*mp.im(mp.zetazero(k))))
    lo, hi = a-100, a+100
    assert hardy_sign(lo)*hardy_sign(hi) == -1
    assert G[0][1] < lo < hi < G[-1][0]
    assert not brackets or brackets[-1][1] < lo
    brackets.append((lo, hi))
assert len(brackets) == budget  # each contains exactly one simple line zero
K = [sum(g[1] < a and b < h[0] for a, b in brackets) for g, h in zip(G, G[1:])]
assert sum(K) == budget
increments = [b-a for a, b in zip(arg_pi, arg_pi[1:])]
assert increments == [k-1 for k in K]
def phase2(delta):
    return 2 if delta % 3 == 0 else -1
print("Gram brackets (units 1e-6):", G)
print("simple zero brackets (same units):", brackets)
print("continued arg/pi:", arg_pi, "bin counts from brackets:", K)
print("twice the cosine scores from endpoints:", list(map(phase2, increments)))
```
