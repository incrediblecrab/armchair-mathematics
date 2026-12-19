```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb

def quotient(a):
    d, b = len(a), len(a) - 1
    parent = [-1]

    def child(v):
        parent.append(v)
        return len(parent) - 1

    for count in a:
        v = child(0)
        for j in range(b):
            w = child(v)
            if j < count:
                for _ in range(b):
                    child(w)

    n = len(parent)
    adj = [[] for _ in parent]
    for v in range(1, n):
        w = parent[v]
        adj[w].append(v)
        adj[v].append(w)
    assert n == d*d + 1 + b*sum(a) and max(map(len, adj)) == d

    # Stable vertex colors on a tree give its automorphism orbits.
    colors, nc = [0]*n, 1
    while True:
        ids = {}
        keys = ((colors[v], tuple(sorted(colors[w] for w in adj[v])))
                for v in range(n))
        colors = [ids.setdefault(key, len(ids)) for key in keys]
        if len(ids) == nc:
            break
        nc = len(ids)

    reps = [colors.index(i) for i in range(nc)]
    Q = [[] for _ in reps]
    for j in range(nc):
        below = [int(c == j) for c in colors]
        for v in range(n-1, 0, -1):
            below[parent[v]] += below[v]
        # Crossing the parent edge shortens exactly below[v] distances
        # to cell j by one; it lengthens all others by one.
        dist = [sum(below[1:])] + [0]*(n-1)
        for v in range(1, n):
            dist[v] = dist[parent[v]] + below[0] - 2*below[v]
        col = [dist[r] for r in reps]
        assert all(dist[v] == col[colors[v]] for v in range(n))
        for row, entry in zip(Q, col):
            row.append(entry)
    return Q

def bounds(Q, m):
    x = [1]*len(Q)
    for t in range(m+1):
        y = [sum(u*v for u, v in zip(row, x)) for row in Q]
        if t == m:
            ratios = [Fraction(u, v) for u, v in zip(y, x)]
            return min(ratios), max(ratios)
        x = y

@lru_cache(None)
def packed_bounds(c, m):
    return bounds(quotient(c), m)

for d in range(3, 8):
    b = d-1
    gaps = []
    packed = smaller = unresolved = 0
    for a in combinations_with_replacement(range(b+1), d):
        k = sum(a)
        if not k:
            continue
        full, rem = divmod(k, b)
        c = (0,)*(d-full-int(rem != 0)) + ((rem,) if rem else ()) + (b,)*full
        if a == c:
            packed += 1
            continue
        Q = quotient(a)
        for m in (24, 48, 96):
            lc, uc = packed_bounds(c, m)
            lt, ut = bounds(Q, m)
            if uc < lt:
                gaps.append((lt-uc, ut-lc, a, c))
                break
            if ut < lc:
                smaller += 1
                print("COUNTEREXAMPLE:", d, k, a, c, "U(T) =", ut, "< L(C) =", lc)
                break
        else:
            unresolved += 1
            print("UNRESOLVED:", d, k, a, c, (lt, ut), (lc, uc))

        if d == 3 and a == (0, 1, 1):
            for t in range(m+1):
                _, u = packed_bounds(c, t)
                l, _ = bounds(Q, t)
                if u < l:
                    print("Example: d=3, n=14, C =", c, "T =", a,
                          "x=Q^%d 1:" % t, "U(C) =", u, "< L(T) =", l)
                    break

    assert packed == d*b
    assert packed + len(gaps) + smaller + unresolved == comb(2*d-1, d)-1
    print("Delta", d, "packed", packed, "certified larger", len(gaps),
          "certified smaller", smaller, "unresolved", unresolved)
    if gaps:
        best = min(gaps, key=lambda g: g[1])
        low, high = min(g[0] for g in gaps), best[1]
        scale = 10**6
        unique = all(g[2] == best[2] or high < g[0] for g in gaps)
        print("  Minimum positive gap enclosed in [%d, %d]/%d;" %
              (int(scale*low), -((-scale*high)//1), scale),
              "T =", best[2], "C =", best[3], "unique closest certified:", unique)
```
