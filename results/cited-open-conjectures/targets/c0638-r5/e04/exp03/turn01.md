```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial

@cache
def P(s, a):
    assert 1 <= a <= s < 2*a + 2
    return sum((-1)**i * comb(2*(a+i)-1, i) * comb(s, a+i)**2
               * factorial(s-a-i) for i in range(s-a+1))

def gap(x):
    return x[1]**2 - x[0]*x[2]

def sign(x):
    return (x > 0) - (x < 0)

def scaled(x):
    return (10**12 * x.numerator) // x.denominator

rows = {}
for n in range(85, 113):
    for k in range(n//2 + 2, min(64, 3*n//5) + 1):
        js = range(k-1, k+2)
        p = tuple(P(n, j) for j in js)
        b = tuple(2*P(n-1, j-1) - P(n-2, j-2) for j in js)
        a = tuple(x-y for x, y in zip(p, b))
        assert min(a+b) > 0
        da, db, dp = map(gap, (a, b, p))
        c = 2*a[1]*b[1] - a[0]*b[2] - b[0]*a[2]
        assert dp == da + db + c
        rows[n, k] = dict(p=p, b=b, da=da, db=db, dp=dp, c=c,
                          share=F(b[1], p[1]), raw=abs(2*b[1]-p[1]),
                          imbalance=F(abs(2*b[1]-p[1]), p[1]),
                          R=F(p[1]**2, p[0]*p[2]),
                          mix=F(c, 2*a[1]*b[1]))

print("centers:", len(rows), "distinct masses:", P.cache_info().currsize)
for field in ("da", "db", "c", "dp"):
    print(field, "sign counts:", dict(sorted(Counter(sign(r[field]) for r in rows.values()).items())))

print("All scaled entries below are exact floors after multiplication by 10^12.")
for field in ("share", "imbalance", "R", "mix"):
    order = sorted(rows, key=lambda nk: rows[nk][field])
    print(field, "min, max:", [(nk, scaled(rows[nk][field])) for nk in (order[0], order[-1])])

near = sorted(rows, key=lambda nk: rows[nk]["imbalance"])[:5]
weak = min(rows, key=lambda nk: rows[nk]["R"])
print("closest to equal mass: (n,k), share, R, C/(2AB)")
for nk in near:
    print(nk, *(scaled(rows[nk][field]) for field in ("share", "R", "mix")))
print("closest by unnormalized |2B-P|:", min(rows, key=lambda nk: rows[nk]["raw"]))

crossings = []
increasing = 0
for n in range(85, 113):
    ks = sorted(k for m, k in rows if m == n)
    shares = [rows[n, k]["share"] for k in ks]
    increasing += all(x < y for x, y in zip(shares, shares[1:]))
    crossings.append(any(x <= F(1, 2) <= y for x, y in zip(shares, shares[1:])))
print("rows with strictly increasing endpoint share:", increasing, "rows straddling 1/2:", sum(crossings))

bad = [nk for nk, r in rows.items() if r["dp"] < 0]
print("counterexamples:", bad)
for nk in dict.fromkeys([near[0], weak] + bad):
    r = rows[nk]
    print("certificate", nk, "P triple:", r["p"], "B triple:", r["b"])
    print("D(P):", r["dp"], "C:", r["c"])
```
