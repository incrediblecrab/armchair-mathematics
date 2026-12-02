```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod
import sympy as sp

q = sp.symbols("q")
h = 15
D = [1]
for j in range(1, h + 1):
    D = [a - b for a, b in zip(D + [0]*j, [0]*j + D)]

@cache
def cleared_weight(parts):
    # D_15 / prod(1-q^k), coefficients in ascending order.
    a = D.copy()
    for k in parts:
        for i in range(k, len(a)):
            a[i] += a[i-k]
        assert not any(a[-k:])
        del a[-k:]
    return a

@cache
def half(i, j):
    # Root indices are distances 0,1,2,3 from a nearer end of P7.
    edges = [(s+t, s+t+1) for s in (0, 7) for t in range(6)]
    edges += [(14, i), (14, 7+j)]
    counts = Counter()
    for mask in range(1 << len(edges)):
        parent = list(range(h))
        size = [1]*h
        for e, (u, v) in enumerate(edges):
            if (mask >> e) & 1:
                while u != parent[u]:
                    u = parent[u]
                while v != parent[v]:
                    v = parent[v]
                parent[u] = v
                size[v] += size[u]
        parts = tuple(sorted(size[v] for v in range(h) if parent[v] == v))
        counts[parts] += (-1)**mask.bit_count()
    coeffs = [0]*106
    for parts, c in counts.items():
        for k, a in enumerate(cleared_weight(parts)):
            coeffs[k] += c*a
    return sp.Poly.from_list(coeffs[::-1], q, domain=sp.ZZ)

# If phi(r)<=105, r has at most four distinct prime divisors
# (five give phi>=480), hence r/phi(r)<=210/48.
bound = 105*210//48
phis = {r: sp.Poly(sp.cyclotomic_poly(r, q), q, domain=sp.ZZ)
        for r in range(1, bound+1) if sp.totient(r) <= 105}
values = {r: int(f.eval(2)) for r, f in phis.items()}

def pairings(inventory):
    a,b,c,d = inventory
    return sorted({tuple(sorted((tuple(sorted(x)), tuple(sorted(y)))))
                   for x,y in [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))]})

summary = Counter()
for inv in combinations_with_replacement(range(4), 4):
    for left, right in combinations(pairings(inv), 2):
        N = sum((half(*x) for x in left), sp.Poly(0,q)) - sum(
            (half(*x) for x in right), sp.Poly(0,q))
        distinct = len(set(inv)) == 4
        summary["comparisons"] += 1
        if N.is_zero:
            print("ZERO G", inv, left, right)
            summary["zero"] += 1
            continue
        v = int(N.eval(2))
        survivors = [r for r,f in phis.items()
                     if r > h and f.degree() <= N.degree()
                     and v % values[r] == 0 and N.rem(f).is_zero]
        summary["nonzero"] += 1
        summary["surviving lengths"] += len(survivors)
        if distinct or survivors:
            low = min(m[0] for m in N.monoms())
            print("left minus right", left, right, "deg", N.degree(),
                  "lowest term", (low, N.nth(low)), "N(2)", v,
                  "surviving (r,d)", [(r,r-h+1) for r in survivors])
        if distinct:
            f = N
            cyclo = []
            for r,p in phis.items():
                e = 0
                while f.degree() >= p.degree() and f.rem(p).is_zero:
                    f = f.exquo(p)
                    e += 1
                if e:
                    cyclo.append((r,e))
            print("all cyclotomic factors (index,multiplicity)", cyclo,
                  "remaining degree after removing q^valuation", f.degree()-low)
print("totals including repeated P7 rootings:", dict(summary))
```
