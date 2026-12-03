```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd
import networkx as nx

n = 35
G = (1 << n) - 1
units = [a for a in range(n) if gcd(a, n) == 1]

def rot(x, t):
    return ((x << t) & G) | (x >> (n - t))

def pts(x):
    return tuple(i for i in range(n) if (x >> i) & 1)

def subs(x):
    p = x
    while p:
        yield p
        p = (p - 1) & x

def orbit_at_zero(B):
    return {tuple(sorted(a * (i - j) % n for i in B))
            for a in units for j in B}

def four_reps():
    seen = set()
    for tail in combinations(range(1, n), 3):
        B = (0,) + tail
        if B not in seen:
            seen.update(orbit_at_zero(B))
            yield B

def full_test(C, t, shifts):
    E = shifts[t]
    K, X, Y = C & E, C & ~E, E & ~C
    d = X.bit_count()
    eligible = [(s, F) for s, F in enumerate(shifts) if not K & ~F]

    def groups(U):
        out = {}
        for p in subs(U):
            w = sum(1 << s for s, F in eligible if not p & ~F)
            out.setdefault(w, []).append(p)
        return out

    left, right = groups(X), groups(Y)
    N = (1 << d) - 1
    net = nx.DiGraph()
    for w, ps in left.items():
        net.add_edge("s", (0, w), capacity=len(ps))
    for v, qs in right.items():
        net.add_edge((1, v), "t", capacity=len(qs))
    for w in left:
        for v in right:
            if not (w & v):
                net.add_edge((0, w), (1, v), capacity=N + 1)
    flow, (reach, _) = nx.minimum_cut(net, "s", "t")
    if flow == N:
        return flow
    L = [p for w, ps in left.items() if (0, w) in reach for p in ps]
    R = [q for v, qs in right.items() if (1, v) not in reach for q in qs]
    assert len(L) + len(R) == 2 * N - flow
    ext = sorted(set([0] + L + R), key=int.bit_count, reverse=True)
    maximal = []
    for p in ext:
        if all(p & ~q for q in maximal):
            maximal.append(p)
    holes = [K | p for p in maximal]
    witnesses = [(i, j, next(s for s, F in eligible
                             if not ((holes[i] | holes[j]) & ~F)))
                 for i, j in combinations_with_replacement(range(len(holes)), 2)]
    down = {0}
    for p in maximal:
        down.update(subs(p))
    count = len(down) << K.bit_count()
    assert count > (1 << C.bit_count())
    print("CERTIFICATE: B,t,maximal holes (point lists),indexed shifts,exact size,star",
          pts(G ^ C), t, list(map(pts, holes)), witnesses, count, 1 << C.bit_count())
    raise SystemExit

def screen(B, sample=False):
    C = G ^ sum(1 << i for i in B)
    shifts = [rot(C, s) for s in range(n)]
    distinct = set(shifts)
    seen_E = {C}
    for t in range(1, n):
        E = shifts[t]
        if E in seen_E:
            continue
        seen_E.update([E, shifts[-t]])  # translating and swapping the anchors
        K, X = C & E, C & ~E
        d = X.bit_count()
        levels = Counter((F & X).bit_count() for F in distinct
                         if not (K & ~F or F & ~(C | E)))
        assert levels[0] == levels[d] == 1
        stats["pairs", d] += 1
        bad = tuple(k for k in range(1, d) if levels[k] >= comb(d, k))
        if bad:
            stats["full tests", d] += 1
            flow = full_test(C, t, shifts)
            survivors[d, bad, flow] += 1
        if sample:
            sample_rows[d, tuple(levels[k] for k in range(1, d))] += 1

reps = list(four_reps())
assert len(reps) == 76
sample_B = (0, 2, 15, 21)
sample_rep = min(orbit_at_zero(sample_B))
stats, survivors, sample_rows = Counter(), Counter(), Counter()
for B in reps:
    screen(B, B == sample_rep)
print("All four-point affine classes (including the 27 unflagged):", len(reps))
print("Anchor pairs up to translation and swap, and full tests:", sorted(stats.items()))
print("Survivors (d,levels reaching threshold,exact matching size):", sorted(survivors.items()))
print("B={0,2,15,21}, affine representative:", sample_rep)
print("Its (d,intermediate counts by level):multiplicity:", sorted(sample_rows.items()))
```
