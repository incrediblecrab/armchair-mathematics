```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, x = ring("q,x", sp.ZZ)
A, B, C, D = (3 << (2*i) for i in range(4))
excluded = {A|B, A|C, A|D, B|C, B|D}
rk = [min(4, f.bit_count()) - (f in excluded) for f in range(256)]
flats = [f for f in range(256)
         if all(rk[f | (1 << e)] > rk[f] for e in range(8) if not (f >> e) & 1)]
print("Vamos flats by rank:", [sum(rk[f] == k for f in flats) for k in range(5)])

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

# Z = zeta^sgn, X = (zeta^rev)^sgn. The dual kernel is X^{-1} Z.
# Thus W H* = X, where W = (Z - x X)/(1-x), including its unit diagonal.
weight = [(-1)**d * sum((x**k for k in range(d+1)), R.zero) for d in range(8)]

@cache
def weighted_extensions(d, i, j):
    return weight[d] * gaussian(4-i, j-i)

levels = [[(f, i) for f in flats for i in range(5) if rk[f]+i == k]
          for k in range(7)]
h = {}
for k in reversed(range(7)):
    d = 7-k
    for f, i in levels[k]:
        v = (-x)**d - weight[d]  # unique top flat, H*[top,top] = 1
        for ell in range(k+1, 7):
            for g, j in levels[ell]:
                if (f & g) == f and i <= j:
                    v -= weighted_extensions(ell-k, i, j) * h[g, j]
        h[f, i] = v

H = h[0, 0]
Q = sp.Symbol("q")
def poly(d):
    return sp.Poly.from_dict(d, (Q,), domain=sp.ZZ)
def coeffs(p):
    return list(reversed(p.all_coeffs()))

assert max(b for a, b in H) == 6 and max(a for a, b in H) <= 6
hc = [poly({(a,): c for (a, b), c in H.items() if b == k}) for k in range(7)]
gamma = []
for k in range(4):
    gamma.append(hc[k] - sum(gamma[j]*comb(6-2*j, k-j) for j in range(k)))
assert all(hc[k] == sum(gamma[j]*comb(6-2*j, k-j)
                        for j in range(4) if j <= k <= 6-j) for k in range(7))
print("gamma rows, ascending q coefficients:", [coeffs(p) for p in gamma])
print("H at q=2, ascending x coefficients:", [p.eval(2) for p in hc])

d, c, b, a = gamma  # a*t^3 + b*t^2 + c*t + d
disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("discriminant degree, leading coefficient, value at 2:",
      disc.degree(), disc.LC(), disc.eval(2))
shift = sp.Poly(Q+2, Q, domain=sp.ZZ)
for name, p in zip(("g0", "g1", "g2", "g3", "disc"), [*gamma, disc]):
    cs = coeffs(p.compose(shift))
    print(name, "shifted by 2: positive/zero/negative counts =",
          tuple(sum(1 for v in cs if sp.sign(v) == s) for s in (1, 0, -1)))

# Primitive signed Sturm remainders; a positive-leading divisor makes
# the pseudo-remainder a positive multiple of the ordinary remainder.
p = disc.sqf_part()
sturm = [p, p.diff()]
while sturm[-1].degree() > 0:
    u, v = sturm[-2:]
    w = -u.prem(v if v.LC() > 0 else -v)
    assert not w.is_zero
    sturm.append(w.primitive()[1])
def variations(vals):
    s = [sp.sign(v) for v in vals if v != 0]
    return sum(i != j for i, j in zip(s, s[1:]))
print("Sturm variations at 2 and +infinity:",
      variations([p.eval(2) for p in sturm]), variations([p.LC() for p in sturm]))
roots = disc.intervals(eps=sp.Rational(1, 1000))
print("all real discriminant roots (isolating intervals, multiplicities):", roots)
cuts = [iv for iv, mult in roots]
negative_gaps = []
for i in range(len(cuts)+1):
    left = cuts[i-1][1] if i else None
    right = cuts[i][0] if i < len(cuts) else None
    sample = ((left+right)/2 if left is not None and right is not None
              else left+1 if left is not None else right-1 if right is not None else 2)
    if disc.eval(sample) < 0:
        negative_gaps.append((i, sample))  # i = number of distinct roots to the left
print("negative discriminant gaps (index, rational sample):", negative_gaps)
```
