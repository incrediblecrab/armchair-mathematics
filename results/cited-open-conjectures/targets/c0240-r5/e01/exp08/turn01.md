```python
from itertools import combinations
from functools import reduce
from operator import or_
from fractions import Fraction
from collections import Counter
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, s, n):
    s %= n
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)

def shapes(n, c):
    seen = set()
    for cuts in combinations(range(1, n), 2*c - 1):
        p = (0,) + cuts
        D = sum((1 << p[j+1]) - (1 << p[j]) for j in range(0, 2*c, 2))
        if D in seen:
            continue
        rev = sum(1 << ((-i) % n) for i in bits(D))
        seen.update(rot(x, s, n) for x in (D, rev) for s in range(n))
        yield D

stats = Counter()
best = {}

def record(key, N, D, n, detail):
    ratio = Fraction(N, 1 << D.bit_count())
    if key not in best or ratio > best[key][0]:
        best[key] = (ratio, n, tuple(bits(D)), N, detail)

for n in range(4, 22):
    full = (1 << n) - 1
    for c in (2, 3):
        for D in shapes(n, c):
            k = D.bit_count()
            target = 1 << k
            E = []
            e = full
            for q in range(1, (n+1)//2 + 1):
                e &= rot(D, 1-q, n)
                if not e:
                    break
                E.append(e)
            R = len(E)
            w = [1] + [1 << (q-2) for q in range(2, R+1)]
            stats["shapes for anchor bound"] += 1

            # Normalize a longest selected window of length L to start at zero.
            # Every length-q subwindow must be pairwise compatible with it.
            for L, anchor in enumerate(E, 1):
                starts = [reduce(or_, (rot(eq, -a, n) for a in bits(anchor)), 0)
                          for eq in E[:L]]
                U = 1 + sum(v.bit_count()*wt for v, wt in zip(starts, w))
                stats["anchored upper bounds"] += 1
                stats["upper bounds strictly over target"] += int(U > target)
                record(("anchor", "k>=4" if k >= 4 else "k<=3",
                        "L>=2" if L >= 2 else "L=1"), U, D, n, L)

            if n > 14:
                continue
            stats["shapes for exact seven-cluster optimization"] += 1
            # Clique vertices are individual windows. Two windows may coexist
            # exactly when their masks of witnessing translates of D intersect.
            translates = [rot(D, t, n) for t in range(n)]
            windows, witnesses, down = [], [], []
            for L in range(1, R+1):
                for a in range(n):
                    W = rot((1 << L)-1, a, n)
                    windows.append(W)
                    witnesses.append(sum(1 << t for t, T in enumerate(translates)
                                         if W & ~T == 0))
                    down.append(sum(1 << ((q-1)*n + (a+j) % n)
                                    for q in range(1, L+1) for j in range(L-q+1)))
            g = nx.Graph()
            g.add_nodes_from(range(len(windows)))
            g.add_edges_from((i, j) for j in range(len(windows)) for i in range(j)
                             if witnesses[i] & witnesses[j])
            opt = 0
            for clique in nx.find_cliques(g):
                C = sum(1 << i for i in clique)
                clusters = []
                for q in range(1, R+1):
                    A = (C >> ((q-1)*n)) & full
                    starts = 1 if A == full else A & ~rot(A, 1, n)
                    for a in bits(starts):
                        width, cover = 0, 0
                        while width < n and A & (1 << ((a+width) % n)):
                            cover |= down[(q-1)*n + (a+width) % n]
                            width += 1
                        clusters.append((cover, (a, width, q)))
                # In a clique a cluster may be expanded to its whole run of
                # starts. Discard a run only if one other run covers it.
                keep = [(v, desc) for v, desc in clusters
                        if not any(v != u and v & ~u == 0 for u, _ in clusters)]
                picks = (keep,) if len(keep) <= 7 else combinations(keep, 7)
                for pick in picks:
                    V = reduce(or_, (v for v, _ in pick), 0)
                    N = 1 + sum(wt * ((V >> (j*n)) & full).bit_count()
                                for j, wt in enumerate(w))
                    opt = max(opt, N)
                    tag = "k>=4" if k >= 4 else "k<=3"
                    desc = tuple(d for _, d in pick)
                    record(("exact", tag, "all"), N, D, n, desc)
                    if any(d[2] >= 2 for d in desc):
                        record(("exact", tag, "uses L>=2"), N, D, n, desc)
                    if N > target:
                        omissions = {0}
                        for i in bits(V):
                            s = windows[i]
                            while s:
                                omissions.add(s)
                                s = (s-1) & windows[i]
                        assert len(omissions) == N
                        assert all(any((u | v) & ~T == 0 for T in translates)
                                   for u in omissions for v in omissions)
                        print("VERIFIED WIN", n, tuple(bits(D)), desc, N, target)
                        raise SystemExit
            if opt == target:
                stats[f"exact ties |D|={k}"] += 1

print("Counts:", dict(stats))
print("Records: ratio, n, D, count, then L (bound) or (start,width,L) clusters (exact)")
for key, value in sorted(best.items()):
    print(key, *value)
```
