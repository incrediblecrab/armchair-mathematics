```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil, floor

K = 40
SCALE = 10**6

def bounds(loads):
    d = len(loads)
    b = d - 1
    p = [-1] + [0] * d + [i + 1 for i in range(d) for _ in range(b)]
    for i, t in enumerate(loads):
        for j in range(b):
            children = min(b, max(0, t - j*b))
            p.extend([1 + d + i*b + j] * children)

    n = len(p)
    degree = [0] * n
    for v in range(1, n):
        degree[v] += 1
        degree[p[v]] += 1
    assert n == 1 + d*d + sum(loads) and max(degree) == d
    leaves = degree.count(1)

    x = [1] * n
    result = []
    for k in range(K + 1):
        m = x.copy()
        for v in range(n - 1, 0, -1):
            m[p[v]] += m[v]
        # Each x[v] contributes to one nonroot subtree per edge to the root.
        y = [sum(m[1:])] + [0] * (n - 1)
        for v in range(1, n):
            y[v] = y[p[v]] + m[0] - 2*m[v]

        a = z = 0
        for v in range(1, n):
            if y[v]*x[a] < y[a]*x[v]:
                a = v
            if y[v]*x[z] > y[z]*x[v]:
                z = v
        result.append((Fraction(y[a], x[a]), Fraction(y[z], x[z])))
        x = y
    return leaves, result

@lru_cache(None)
def complete(d, total):
    capacity = (d - 1)**2
    loads = tuple(min(capacity, max(0, total - i*capacity)) for i in range(d))
    return loads, bounds(loads)

def grid(lo, hi):
    return floor(lo*SCALE), ceil(hi*SCALE)

print("Interval endpoints printed as integers have denominator", SCALE)
for d in (4, 5):
    b = d - 1
    hist = Counter()
    rows = []
    orders = set()
    for t in combinations_with_replacement(range(b*b + 1), d):
        rem = [v % b for v in t if v % b]
        if len(rem) != 2 or sum(rem) <= b:
            continue
        total = sum(t)
        n = 1 + d*d + total
        orders.add(n)
        c, (c_leaves, C) = complete(d, total)
        t_leaves, T = bounds(t)
        assert t_leaves == c_leaves
        first = None
        for k, ((lc, uc), (lt, ut)) in enumerate(zip(C, T)):
            if uc < lt or ut < lc:
                direction = "C<T" if uc < lt else "T<C"
                first = (k, direction, (uc, lt) if uc < lt else (ut, lc))
                break
        hist[(first[1], first[0]) if first else ("unresolved", K)] += 1
        lc, uc = C[K]
        lt, ut = T[K]
        rows.append((lt - uc, ut - lc, t, c, n, (lc, uc), (lt, ut), first))
        if ut < lc:
            print("COUNTEREXAMPLE:", d, n, t, c, "first certificate:", first)

    assert len(rows) == {4: 60, 5: 910}[d]
    best = min(rows, key=lambda row: row[1])
    lo, hi, t, c, n, ci, ti, first = best
    other_lo = min(row[0] for row in rows if row[2] != t)
    print("degree, cases, orders:", d, len(rows), sorted(orders))
    print("first separating powers:", sorted(hist.items()))
    print("minimum gap among all cases, enclosed:", grid(min(r[0] for r in rows), hi))
    print("closest tuple, packed tuple, n:", t, c, n)
    print("closest uniquely certified:", hi < other_lo,
          "lower bound for every other gap:", floor(other_lo*SCALE))
    print("closest C, T, T-C intervals:", grid(*ci), grid(*ti), grid(lo, hi))
    if first:
        k, direction, (left, right) = first
        print("closest first separator:", k, direction, f"{left} < {right}")
```
