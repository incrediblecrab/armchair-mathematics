```python
from itertools import combinations
from collections import Counter

# Analyze the exact image S of the exterior cube in the cubic k=3 row
# graph, not just its containing component. A nonconstant column with
# both sensitivity caps <=1 is a literal: any crossing propagates across
# every transverse square since both its endpoints have spent their cap.
# Hence each of its two fibers is connected and has exactly half the
# exterior cube. Their row images must be connected; none can be
# strictly contained in another literal fiber image (S is the exact image).
def connected(S, adj):
    seen = {next(iter(S))}
    stack = list(seen)
    while stack:
        new = (adj[stack.pop()] & S) - seen
        stack.extend(new)
        seen.update(new)
    return seen == S

for t in (2, 3):
    mark = (1 << t) - 1
    D = 1 | (1 << mark)
    for V in (0, 1 << mark):
        R = {}
        for F in range(256):
            if F & D != V:
                continue
            r = tuple(min(2 + ((H >> a) & 1) - ((D >> a) & 1)
                          - sum(((H >> a) ^ (H >> (a ^ (1 << j)))) & 1
                                for j in range(3))
                          for H in (F, F ^ D)) for a in range(8))
            if min(r) >= 0:
                R[F] = r
        adj = {F: {G for G in R if G != F
                   and (F ^ G).bit_count() % 2 == 0
                   and all(min(R[F][a], R[G][a]) > 0
                           for a in range(8) if ((F ^ G) >> a) & 1)}
               for F in R}
        hist = Counter()
        for size in range(1, len(R) + 1):
            for rows in combinations(R, size):
                S = set(rows)
                if not connected(S, adj):
                    continue
                cost, halves = {}, []
                impossible = False
                for a in range(8):
                    P = {F for F in S if (F >> a) & 1}
                    N = S - P
                    if not P or not N:
                        continue
                    u = max(R[F][a] for F in N)
                    v = max(R[F][a] for F in P)
                    if min(u, v) == 0:
                        impossible = True
                        break
                    if max(u, v) <= 1:
                        halves.extend((P, N))
                        cost[a] = 1
                    else:
                        # Column degree <=2: telescope address differences
                        # from a fixed marked column. Every active derivative
                        # has density >=1/2; total influence <=2uv/(u+v).
                        cost[a] = 4*u*v // (u+v)
                if impossible or any(not connected(H, adj) for H in halves):
                    continue
                if any(H < K for H in halves for K in halves):
                    continue
                # A separating projection detects every exterior row change.
                best = min(sum(cost[a] for a in J)
                           for k in range(len(cost) + 1) for J in combinations(cost, k)
                           if len({tuple((F >> a) & 1 for a in J) for F in S}) == size)
                hist[size, best] += 1
                if best > 2:
                    print("unresolved:", t, V, rows, best)
        print("distance", t, "second color", int(bool(V)),
              "(image size, exterior support bound):", sorted(hist.items()))
        assert all(bound <= 2 for size, bound in hist)
```
