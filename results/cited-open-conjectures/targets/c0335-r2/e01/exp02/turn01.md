```python
from fractions import Fraction as F
from functools import cache
from collections import Counter

def hub_quotient(D, h, q, r):
    b = D - 1
    cells = [(s, d) for s in range(2) for d in range(h + 1)]
    def entry(s, d, t, e):
        m = 1 if e == 0 else (q, r)[t] * b**(e - 1)
        if s != t:
            return m * (d + 1 + e)
        # Subtract twice the common path length, summed over targets.
        return m * (d + e) - 2 * sum(b**(e-j) for j in range(1, min(d, e)+1))
    return [[entry(s, d, t, e) for t, e in cells] for s, d in cells]

def complete_quotient(D, n):
    b = D - 1
    p = [-1] + [0 if i <= D else 1 + (i-D-1)//b for i in range(1, n)]
    children = [[] for _ in p]
    for i in range(1, n):
        children[p[i]].append(i)
    assert max(len(ch) + (i != 0) for i, ch in enumerate(children)) == D

    # Group by rooted subtree shape and the orbit of the parent.
    shape, orbit = [0]*n, [0]*n
    shapes, orbits = {}, {}
    for i in reversed(range(n)):
        key = tuple(sorted(shape[j] for j in children[i]))
        shape[i] = shapes.setdefault(key, len(shapes))
    for i in range(n):
        key = (-1 if i == 0 else orbit[p[i]], shape[i])
        orbit[i] = orbits.setdefault(key, len(orbits))
    k = len(orbits)
    reps = [orbit.index(a) for a in range(k)]
    Q = [[0]*k for _ in reps]
    for a in range(k):
        # Column a: distances to cell a from EVERY vertex, by rerooting.
        sub = [int(o == a) for o in orbit]
        for i in range(n-1, 0, -1):
            sub[p[i]] += sub[i]
        y = [sum(sub[1:])] + [0]*(n-1)
        for i in range(1, n):
            y[i] = y[p[i]] + sub[0] - 2*sub[i]
        for s, v in enumerate(reps):
            Q[s][a] = y[v]
        assert all(y[i] == Q[orbit[i]][a] for i in range(n))
    return Q

def bounds(Q):
    x = [1]*len(Q)
    out = []
    for k in range(65):
        y = [sum(a*v for a, v in zip(row, x)) for row in Q]
        ratios = [F(v, u) for v, u in zip(y, x)]
        out.append((min(ratios), max(ratios)))
        if out[-1][1] - out[-1][0] < F(1, 10**9):
            return out
        x = y
    raise ArithmeticError("Bounds failed to tighten")

@cache
def complete_bounds(D, n):
    return bounds(complete_quotient(D, n))

def at(B, k):
    return B[min(k, len(B)-1)]

def rounded_interval(lo, hi, scale=10**6):
    return (F((lo*scale).__floor__(), scale), F((hi*scale).__ceil__(), scale))

rows = []
for D in range(4, 9):
    b = D-1
    for h in range(2, 5):
        for q in range(1, b):
            for r in range(1, q+1):
                if q+r < D:
                    continue
                n = 2 + (q+r)*((b**h-1)//(b-1))
                assert n > D*D+1
                P = (D, h, q, r, n)
                T, C = bounds(hub_quotient(D, h, q, r)), complete_bounds(D, n)
                for k in range(max(len(T), len(C))):
                    lt, ut = at(T, k)
                    lc, uc = at(C, k)
                    if ut < lc or uc < lt:
                        break
                else:
                    raise ArithmeticError(("Unresolved", P, T[-1], C[-1]))
                sign = "T<C" if ut < lc else "C<T"
                if sign == "T<C" or P == (4, 2, 2, 2, 18):
                    print("certificate (D,h,q,r,n), power k for x=Q^k 1, [L,U]:",
                          P, k, "T", (lt,ut), "C", (lc,uc), sign)
                rows.append((P, T, C, sign, k))

print("orders:", min(a[0][-1] for a in rows), "to", max(a[0][-1] for a in rows))
print("outcomes:", dict(Counter(a[3] for a in rows)),
      "by first separating power:", dict(sorted(Counter(a[4] for a in rows).items())))
print("equal-load outcomes:", dict(Counter(a[3] for a in rows if a[0][2] == a[0][3])))

def rel(row):
    _, T, C, _, _ = row
    lt, ut = T[-1]
    lc, uc = C[-1]
    return lt/uc-1, ut/lc-1

for D in range(4, 9):
    group = [a for a in rows if a[0][0] == D]
    best = min(group, key=lambda a: rel(a)[1])
    print("degree", D, "tested", len(group), "smallest relative excess (rhoT/rhoC-1):",
          best[0], tuple(map(str, rounded_interval(*rel(best)))),
          "strict minimum certified:", all(a is best or rel(best)[1] < rel(a)[0] for a in group))

if all(a[3] == "C<T" for a in rows):
    K = max(a[4] for a in rows)
    def coarse_ratio(a):
        return at(a[1], K)[0] / at(a[2], K)[1]
    a = min(rows, key=coarse_ratio)
    print("uniform certificate: k =", K, "min L_T(k)/U_C(k) =", coarse_ratio(a), "at", a[0])
    best = min(rows, key=lambda a: rel(a)[1])
    print("closest relative case", best[0], "T interval", tuple(map(str, rounded_interval(*best[1][-1]))),
          "C interval", tuple(map(str, rounded_interval(*best[2][-1]))))
```
