```python
from fractions import Fraction as Q
from itertools import combinations_with_replacement

def bfs_parents(n, internal):
    degrees = internal + (1,) * (n - len(internal))
    p = [-1]
    for v, d in enumerate(degrees):
        p.extend([v] * (d if v == 0 else d - 1))
    assert len(p) == n and all(0 <= p[v] < v for v in range(1, n))
    return p

def distance_product(p, x):
    # Each edge contributes its descendant-side weight to (Dx)[root].
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def bounds(p, t):
    x = [1] * len(p)
    for _ in range(t):
        x = distance_product(p, x)
    ratios = [Q(a, b) for a, b in zip(distance_product(p, x), x)]
    return min(ratios), max(ratios)

def grid(a, b, scale=10**8):
    return int(a * scale // 1), int(-((-b * scale) // 1))

groups = {}
wins = []
for delta in (4, 5, 6):
    for n in range(delta**2 + 2, delta**2 + 2*delta + 1):
        full, rem = divmod(n - 2, delta - 1)
        complete = (delta,) * full + ((rem + 1,) if rem else ())
        k0 = len(complete)
        pc = bfs_parents(n, complete)
        lc, uc = bounds(pc, 40)
        for extra in (1, 2):
            k = k0 + extra
            group = groups.setdefault((delta, extra), {
                "total": 0, "mean": 0, "spectral": 0, "win": 0,
                "guarantees": [], "survivors": []
            })
            for tail in combinations_with_replacement(range(delta, 1, -1), k - 1):
                ds = (delta,) + tail
                if sum(ds) - k != n - 2:
                    continue
                group["total"] += 1
                pt = bfs_parents(n, ds)
                mean = Q(sum(distance_product(pt, [1]*n)), n)
                if mean > uc:
                    group["mean"] += 1
                    group["guarantees"].append(mean - uc)
                    continue
                t = 40
                cl, cu = lc, uc
                tl, tu = bounds(pt, t)
                while not (tl > cu or tu < cl):
                    t *= 2
                    if t > 320:
                        raise ArithmeticError(("unresolved", delta, n, ds))
                    cl, cu = bounds(pc, t)
                    tl, tu = bounds(pt, t)
                gaplo, gaphi = tl - cu, tu - cl
                group["guarantees"].append(gaplo)
                group["survivors"].append((gaplo, gaphi, n, ds, cl, cu, tl, tu, t))
                if tu < cl:
                    group["win"] += 1
                    wins.append((delta, n, complete, ds, t, tu, cl))
                else:
                    group["spectral"] += 1

print("Grid interval endpoints below are integers in units of 1/100000000.")
for key, g in groups.items():
    print("delta,extra =", key, {k: g[k] for k in ("total","mean","spectral","win")})
    if g["guarantees"]:
        m = min(g["guarantees"])
        print("  uniform certified lower bound on rho(T)-rho(C):", grid(m,m)[0])
    if g["survivors"]:
        ranked = sorted(g["survivors"], key=lambda a: a[1])
        a,b,n,ds,cl,cu,tl,tu,t = ranked[0]
        print("  smallest gap among mean-screen survivors: n,internal =", n, ds,
              "gap", grid(a,b), "C", grid(cl,cu), "T", grid(tl,tu),
              "power", t, "rank separated", all(b < r[0] for r in ranked[1:]))
print("Total winners:", len(wins))
for delta, n, complete, ds, t, tu, cl in wins[:5]:
    print("WIN: delta,n,C-internal,T-internal,power =", delta,n,complete,ds,t)
    print("max_i (D_T x)_i/x_i =", tu, "<", cl, "= min_i (D_C y)_i/y_i")
```
