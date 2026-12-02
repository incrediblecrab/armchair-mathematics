```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

L, R = 0b0000111, 0b1111000
V = L | R

def mixed(b):
    return bool(b & L) and bool(b & R)

@cache
def partitions(mask):
    if not mask:
        return ((),)
    first = mask & -mask
    out = []
    b = mask
    while b:
        if b & first and (b == first or mixed(b)):
            out.extend((b,) + rest for rest in partitions(mask ^ b))
        b = (b - 1) & mask
    return tuple(out)

def orbit(blocks):
    return tuple(sorted(((b & L).bit_count(), (b & R).bit_count())
                        for b in blocks))

supports = [(z, B, orbit(B)) for z in range(V + 1) if z == 0 or mixed(z)
            for B in partitions(V ^ z)]
# Vertex permutations within each side and independent coordinate gain shifts
# act transitively on the labeled flats represented by each orbit.
representative = {s: (z, B) for z, B, s in supports}
types = sorted(representative, key=len)
bottom = orbit(tuple(1 << i for i in range(7)))
upper = {}
for s, (z, A) in representative.items():
    counts = Counter()
    for Z, B, t in supports:
        if len(B) >= len(A) or z & ~Z:
            continue
        surviving = [a for a in A if a & ~Z]
        if all(any((a & b) == a for b in B) for a in surviving):
            e = len(surviving) - len(B)
            assert e >= 0
            counts[t, e] += 1
    upper[s] = counts
print("supports, orbits:", len(supports), len(types))

def dual_chow(q):
    # U = zeta^sgn, W = (zeta^rev)^sgn, K = W^{-1} U.
    # Definition 2.4 gives ((U-xW)/(1-x)) H* = W.
    # The left matrix has interval entries (-1)^d (1+x+...+x^d).
    H = {(): (1,)}
    assert sum(n*q**e for (t,e),n in upper[bottom].items() if len(t)==6) == 12*q
    for s in types:
        r = len(s)
        if not r:
            continue
        h = [0]*r + [(-1)**r]
        for (t, e), n in upper[s].items():
            d = r - len(t)
            weight = (-1)**(d + 1) * n * q**e
            for i, v in enumerate(H[t]):
                for j in range(d + 1):
                    h[i + j] += weight*v
        assert h.pop() == 0 and h == h[::-1]
        H[s] = tuple(h)
    return H[bottom]

def gamma(h):
    g = []
    for i in range(4):
        g.append(h[i] - sum(g[j]*comb(6-2*j, i-j) for j in range(i)))
    assert all(v >= 0 for v in g)
    return tuple(g)

m, y = sp.symbols("m y")
hs = {q: dual_chow(q) for q in range(2, 10)}
gs = {q: gamma(h) for q, h in hs.items()}
print("H_2 ascending:", hs[2])
print("gamma samples m=2,...,8:", [gs[q] for q in range(2, 9)])

# Each bottom-to-top chain starts with seven free blocks and must absorb
# at least one. Its total multiplicity exponent is therefore at most six.
G = [sp.Poly(sp.interpolate([(q, gs[q][i]) for q in range(2, 9)], m),
             m, domain=sp.ZZ) for i in range(4)]
assert all(p.eval(9) == gs[9][i] for i, p in enumerate(G))
a, b, c, d = G
print("R_m(y) coefficients from cubic to constant:")
for p in G:
    print(p.as_expr())

D = b**2*c**2 - 4*a*c**3 - 4*b**3*d - 27*a**2*d**2 + 18*a*b*c*d
assert not D.is_zero
isol = D.intervals(eps=sp.Rational(1, 1000), inf=2)
print("disc degree, value at 2, real-root isolators on [2,infinity):",
      D.degree(), D.eval(2), isol)
shifted = D.shift(2).all_coeffs()
print("disc(m+2) coefficients: min, max:", min(shifted), max(shifted))

# Look for a short certificate using the same two separators for all m >= 2.
def strict_sign(p):
    u = p.shift(2)
    if u.TC() > 0 and all(v >= 0 for v in u.all_coeffs()):
        return 1
    if u.TC() < 0 and all(v <= 0 for v in u.all_coeffs()):
        return -1
    return 0

def at(v):
    return ((a*v + b)*v + c)*v + d

print("shift-certified signs of the four R coefficients:", [strict_sign(p) for p in G])
for lo in range(-2, -301, -1):
    if strict_sign(at(lo)) != 1:
        continue
    hi = next((v for v in range(-1, lo, -1) if strict_sign(at(v)) == -1), None)
    if hi is not None:
        print("uniform separators (R(lo)>0, R(hi)<0):", lo, hi)
        print("R_{m+2}(lo), -R_{m+2}(hi), ascending coefficients:",
              at(lo).shift(2).all_coeffs()[::-1],
              (-at(hi)).shift(2).all_coeffs()[::-1])
        break

# Check integers on both sides of every isolated discriminant root, including
# roots that are themselves integers. This samples every sign region containing
# an admissible integer, including the unbounded region.
test = {2}
for (l, r), mult in isol:
    test.update(range(max(2, int(sp.floor(l))-1), int(sp.ceiling(r))+2))
for q in sorted(test):
    val = D.eval(q)
    print("integer sign sample:", q, sp.sign(val))
    if val <= 0:
        rq = sp.Poly.from_list([p.eval(q) for p in G], y)
        print("m, H ascending, R, discriminant, R real-root isolators:",
              q, dual_chow(q), rq.as_expr(), val, rq.intervals())
```
