```python
from functools import cache
from fractions import Fraction
from math import comb
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

R, u, v, w = ring("u,v,w", QQ)
a, b, q = u + 3, v + 2, w + 2
pairs = QQ(1, 2) * b * (b - 1)
rank = (0, 1, 1, 2, 2, 2, 3)
N = (
    (1, a, b, 1, a*b, pairs, 1),
    (0, 1, 0, 1, b, 0, 1),
    (0, 0, 1, 0, a, b-1, 1),
    (0, 0, 0, 1, 0, 0, 1),
    (0, 0, 0, 0, 1, 0, 1),
    (0, 0, 0, 0, 0, 1, 1),
    (0, 0, 0, 0, 0, 0, 1),
)

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

# Top column of A H* = Z, using Propositions 4.6-4.7.
# A_st = (-1)^d(1+x+...+x^d), Z_st = (-x)^d.
h = {}
for i in reversed(range(7)):
    for j in reversed(range(5)):
        r = 7 - rank[i] - j
        row = [R.zero for _ in range(r+1)]
        row[r] = R((-1)**r)
        for k in range(i, 7):
            if not N[i][k]:
                continue
            for ell in range(j, 5):
                d = rank[k] - rank[i] + ell - j
                if not d:
                    continue
                count = N[i][k] * gaussian(4-j, ell-j)
                for m, coeff in enumerate(h[k, ell]):
                    if coeff:
                        term = (-1)**(d+1) * count * coeff
                        for z in range(m, m+d+1):
                            row[z] = row[z] + term
        if r:
            assert not row[-1] and row[:-1] == row[:-1][::-1]
        h[i, j] = row

H = h[0, 0][:-1]
rem = H.copy()
g = []
for k in range(4):
    c = rem[k]
    g.append(c)
    for j in range(7-2*k):
        rem[k+j] = rem[k+j] - comb(6-2*k, j)*c
assert not any(rem)
g0, g1, g2, g3 = g
assert g0 == q**6 * (a*b + pairs - b)
D = (g1*g2)**2 - 4*g0*g2**3 - 4*g3*g1**3 - 27*(g0*g3)**2 + 18*g0*g1*g2*g3
origin = (0, 0, 0)

def stats(p):
    return {
        "degrees": tuple(max(m[i] for m in p) for i in range(3)),
        "terms": len(p), "negative": sum(c < 0 for c in p.values()),
        "min_nonzero": str(min(p.values())), "constant": str(p.get(origin, 0))
    }

print("At (a,b,q)=(3,2,2):")
print("H ascending:", [int(p[origin]) for p in H])
print("gamma ascending:", [int(p[origin]) for p in g])
print("shifted gamma coefficient statistics:", [stats(p) for p in g])
print("shifted cubic discriminant:", stats(D))
if any(c < 0 for c in D.values()):
    print("first negative terms:", [(m, str(c)) for m,c in D.items() if c < 0][:6])

# Look for two small rational sign witnesses valid on the entire shifted orthant.
support = sorted(set().union(*(p.keys() for p in g)))
rows = [[2*p.get(m, 0) for p in g] for m in support]
assert all(int(c) == c for row in rows for c in row)
rows = [tuple(map(int, row)) for row in rows]
cuts = sorted({Fraction(n, d) for n in range(1, 33) for d in range(1, 33)},
              key=lambda f: (max(f.numerator, f.denominator), f.denominator))
neg, pos = [], []
for f in cuts:
    n, d = f.numerator, f.denominator
    vals = [d**3*A - n*d*d*B + n*n*d*C - n**3*E for A,B,C,E in rows]
    const = vals[support.index(origin)]
    if max(vals) <= 0 and const < 0:
        neg.append(f)
    if min(vals) >= 0 and const > 0:
        pos.append(f)
witness = next(((s,t) for s in neg for t in pos if s < t), None)
if witness:
    for f in reversed(witness):
        n, d = f.numerator, f.denominator
        p = 2*(d**3*g0 - n*d*d*g1 + n*n*d*g2 - n**3*g3)
        print("2*d^3*gamma(-n/d) at", str(-f), stats(p), "max_nonzero", str(max(p.values())))
else:
    print("No common pair of rational sign witnesses in the tested range.")
```
