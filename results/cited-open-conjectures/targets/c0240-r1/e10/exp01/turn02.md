```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import isqrt
import networkx as nx

def mask(xs):
    return sum(1 << x for x in xs)

def points(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

def search():
    d = 10
    graphs = []
    atlas_counts = Counter()
    for G in nx.graph_atlas_g():
        if len(G) != 7 or G.number_of_edges() != 9:
            continue
        atlas_counts["all"] += 1
        edges = [frozenset(e) for e in G.edges()]
        required = sorted({tuple(sorted(a | b)) for a, b in combinations(edges, 2)
                           if not a & b})
        k = len(required)
        if k > d:
            continue
        atlas_counts["at most 10 forced hosts"] += 1
        # A mark outside all forced unions needs at least two NEW hosts:
        # it must co-occur with six other marks, at most three per host.
        minimum = k + (2 if len(set().union(*required)) < 7 else 0)
        if minimum > d:
            continue
        R0, R1 = next((set(a), set(b)) for a, b in combinations(required, 2)
                      if len(set(a) & set(b)) == 3)
        lost, = R0 - R1
        gained, = R1 - R0
        shared = sorted(R0 & R1)
        rest = sorted(set(G) - (R0 | R1))
        maximal = [tuple(sorted(e)) for e in edges] + [(v,) for v in G if not G.degree(v)]
        graphs.append((G.name, minimum, lost, gained, shared, rest, required, maximal))
    print("graph filters:", dict(atlas_counts), "remaining (atlas, minimum hosts):",
          [(g[0], g[1]) for g in graphs], flush=True)

    for n in range(25, 41):
        if not any(n % p == 0 for p in range(2, isqrt(n) + 1)):
            continue
        counts = Counter()
        full = (1 << n) - 1
        roots = [[h for h in range(n) if d*h % n == v] for v in range(n)]
        for m in range(2, n + 1):
            if n % m:
                continue
            s = n // m
            blocks, length = divmod(d, m)
            if not length or blocks >= s:
                continue
            # R0,R1 force hosts differing by one exchange. In cycles of
            # their relative shift there is exactly one partial run; every
            # other cycle is full or empty. A unit sends the shift to s,
            # and a translation puts the start of the partial run at 0.
            end = length * s
            partial = mask(j*s for j in range(length))
            cosets = [mask(range(i, n, s)) for i in range(s)]
            for occupied in combinations(range(1, s), blocks):
                D = partial | sum(cosets[i] for i in occupied)
                hosts = [((D << h) | (D >> (n-h))) & full for h in range(n)]
                common = D & hosts[s]
                assert D ^ common == 1 and hosts[s] ^ common == 1 << end
                incidence = [0]*n
                for h, H in enumerate(hosts):
                    for x in points(H):
                        incidence[x] |= 1 << h
                counts["normalized hosts"] += 1
                for middle in combinations(points(common), 3):
                    Q = common ^ mask(middle)
                    T = full
                    for x in points(Q):
                        T &= incidence[x]
                    t = T.bit_count()
                    counts["anchors"] += 1
                    if t < min(g[1] for g in graphs):
                        continue
                    counts["enough shifts"] += 1
                    fixed = (0, end, *middle)
                    through = [T & a for a in incidence]
                    if any(through[x].bit_count() < 2 for x in fixed):
                        continue
                    if not through[0] & through[end]:
                        continue
                    outer = [x for x in points(full ^ (D | (1 << end)))
                             if through[x].bit_count() >= 2
                             and all(through[x] & through[y] for y in fixed)]
                    for u, v in combinations(outer, 2):
                        if not through[u] & through[v]:
                            continue
                        counts["seven-mark placements"] += 1
                        for name, minimum, lost, gained, shared, rest, required, maximal in graphs:
                            if t < minimum:
                                continue
                            for inside in permutations(middle):
                                for outside in ((u, v), (v, u)):
                                    f = dict(zip([lost, gained, *shared, *rest],
                                                 [0, end, *inside, *outside]))
                                    counts["labeled tests"] += 1
                                    for r in required:
                                        R = tuple(f[i] for i in r)
                                        delta = (sum(R) - sum(middle)) % n
                                        target = Q | mask(R)
                                        if not any(hosts[h] == target for h in roots[delta]):
                                            break
                                    else:
                                        counts["all forced unions"] += 1
                                        P = [mask(f[i] for i in p) for p in maximal]
                                        table = []
                                        for i, j in combinations_with_replacement(range(len(P)), 2):
                                            U = Q | P[i] | P[j]
                                            h = next((h for h in points(T) if not U & ~hosts[h]), None)
                                            if h is None:
                                                break
                                            table.append((i, j, h))
                                        else:
                                            patterns = {0, *(1 << x for x in f.values()), *P}
                                            omissions = {mask(q) | p for a in range(7)
                                                         for q in combinations(points(Q), a)
                                                         for p in patterns}
                                            assert len(omissions) == 1088 > 2**d
                                            print("WIN", n, name, "D", list(points(D)),
                                                  "B", list(points(full ^ D)), "Q", list(points(Q)),
                                                  "marks", f, "maximal", [list(points(p)) for p in P],
                                                  "pair shifts", table, "size", len(omissions))
                                            return
        print(n, dict(counts), flush=True)
    print("Complete: no realization at any composite order 25 through 40.")

search()
```
