```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
m, n = u + 4, v + 4

@cache
def partitions(sizes):
    if not sizes:
        return ((),)
    a, *rest = sizes
    out = []
    for p in partitions(tuple(rest)):
        out.append((a,) + p)
        for i in range(len(p)):
            out.append(p[:i] + (p[i] + a,) + p[i+1:])
    return tuple(out)

@cache
def coarsen(A):
    counts = Counter()
    for mask in range(1 << len(A)):
        keep = tuple(a for i, a in enumerate(A) if mask >> i & 1)
        if 6 - sum(keep) == 1:
            continue
        for B in partitions(keep):
            counts[tuple(sorted(B)), len(keep) - len(B)] += 1
    result = defaultdict(lambda: R.zero)
    for (B, exponent), count in counts.items():
        result[B] += count * m**exponent
    return dict(result)

@cache
def steps(A, j, rank):
    return [(B, k, w * (n if (j,k) == (0,1) else 1))
            for B, w in coarsen(A).items() for k in range(j, 3)
            if 6 - len(B) + k == rank]

@cache
def flags(A, j, mask):
    if not mask:
        return R.one
    bit = mask & -mask
    return sum((w * flags(B, k, mask ^ bit)
                for B, k, w in steps(A, j, bit.bit_length())), R.zero)

bottom = (1,)*6
h = [flags(bottom, 0, mask) for mask in range(128)]
assert h[1] == 15*m + n
for bit in (1,2,4,8,16,32,64):
    for mask in range(128):
        if mask & bit:
            h[mask] = h[mask] - h[mask ^ bit]
g = [R.zero for _ in range(4)]
for S in range(64):
    if not S & (S << 1):
        g[S.bit_count()] += h[127 ^ S]
assert g[0] == 5*(m-1)*(n-1)*(m+1)*(2*m+1)*(3*m+1)*(4*m+1)

M, N = sp.symbols("M N")
for i, f in enumerate(g):
    plain = sp.Poly(f.as_expr().subs({u.as_expr():M-4, v.as_expr():N-4}), M, N)
    print("gamma", i, "rows [constant in n, slope in n], ascending powers of m:",
          [[plain.coeff_monomial(M**k*N**j) for j in range(2)] for k in range(6)])
gg = [int(f.get((0,0),0)) for f in g]
print("(4,4) gamma:", gg)
print("(4,4) H* ascending:", [sum(gg[i]*comb(7-2*i,k-i)
      for i in range(4) if 0 <= k-i <= 7-2*i) for k in range(8)])

d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
for j in range(5):
    row = [int(D.get((i,j),0)) for i in range(21)]
    print("disc shifted, v degree", j, ": min, max, constant in u =", min(row), max(row), row[0])

def at(q):
    p, den = q.numerator, q.denominator
    return sum((g[i]*(-p)**i*den**(3-i) for i in range(4)), R.zero)

qs = sorted({Fraction(p,q) for p in range(1,21) for q in range(1,41)},
            key=lambda t:(t.numerator+t.denominator,t.denominator))
def strictly_signed(f, sign):
    return sign*f.get((0,0),0) > 0 and all(sign*x >= 0 for x in f.values())
neg = [q for q in qs if strictly_signed(at(q), -1)]
pos = [q for q in qs if strictly_signed(at(q), 1)]
pair = next(((s,t) for s in neg for t in pos if t>s), None)
print("uniform negative-root separators (magnitudes):", pair)
if pair:
    for q in pair:
        f = at(q)
        print("den^3 Gamma(-%s), rows by v-power, ascending u:" % q,
              [[int(f.get((i,j),0)) for i in range(6)] for j in range(2)])
```
