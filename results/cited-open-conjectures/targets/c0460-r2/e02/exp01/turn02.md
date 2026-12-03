```python
from collections import defaultdict
from itertools import product
from math import isqrt, prod

# A[i][i] counts loops once; A[i][j] counts parallel edges.
def degrees(A):
    return tuple(sum(row) + row[i] for i, row in enumerate(A))

def canonical(A):
    n = len(A)
    initial = defaultdict(list)
    nbr = []
    for i, row in enumerate(A):
        initial[(sum(row), row[i], tuple(sorted(row)))].append(i)
        nbr.append(tuple(j for j, m in enumerate(row) for _ in range(m)))
    width = max(map(len, nbr)).bit_length()
    twins = [
        {j for j in range(i) if A[i][i] == A[j][j]
         and all(A[i][h] == A[j][h] for h in range(n) if h not in (i, j))}
        for i in range(n)
    ]

    def visit(P):
        while len(P) < n:
            weights = [0] * n
            for t, C in enumerate(P):
                for v in C:
                    weights[v] = 1 << (width * t)
            refined = []
            for C in P:
                if len(C) == 1:
                    refined.append(C)
                    continue
                groups = defaultdict(list)
                for v in C:
                    groups[sum(weights[w] for w in nbr[v])].append(v)
                refined.extend(tuple(groups[s]) for s in sorted(groups))
            if len(refined) == len(P):
                break
            P = refined
        if len(P) == n:
            order = [C[0] for C in P]
            return bytes(A[u][v] for i, u in enumerate(order) for v in order[i:])
        t = min((i for i, C in enumerate(P) if len(C) > 1),
                key=lambda i: len(P[i]))
        C = P[t]
        used = set()
        keys = []
        for v in C:
            if not (twins[v] & used):
                rest = tuple(w for w in C if w != v)
                keys.append(visit(P[:t] + [(v,), rest] + P[t+1:]))
            used.add(v)
        return min(keys)

    return visit([tuple(initial[s]) for s in sorted(initial)])

# Inverse to contracting a nonloop edge. Every connected core on >1
# vertex admits such a contraction, preserving rank and minimum degree.
def splits(A):
    n = len(A)
    for v, d in enumerate(degrees(A)):
        if d < 4:
            continue
        N = [u for u in range(n) if u != v and A[v][u]]
        L = A[v][v]
        for move in product(*(range(A[v][u] + 1) for u in N)):
            stay = tuple(A[v][u] - a for u, a in zip(N, move))
            for cross in range(L + 1):
                for newloops in range(L - cross + 1):
                    oldloops = L - cross - newloops
                    if (newloops, move) > (oldloops, stay):
                        continue
                    if min(2*newloops + cross + sum(move),
                           2*oldloops + cross + sum(stay)) < 2:
                        continue
                    B = [list(row) + [0] for row in A] + [[0]*(n+1)]
                    B[v][v], B[n][n] = oldloops, newloops
                    B[v][n] = B[n][v] = 1 + cross
                    for u, a, b in zip(N, move, stay):
                        B[n][u] = B[u][n] = a
                        B[v][u] = B[u][v] = b
                    yield tuple(map(tuple, B))

Q = 10**12
for k in range(2, 7):
    level = [((k,),)]
    by_order = []
    assignments = survivors = 0
    profiles = set()
    while level:
        by_order.append(len(level))
        nxt = {}
        for A in level:
            ds = degrees(A)
            n = len(A)
            assert min(ds) >= 3 and sum(ds) == 2*(k+n-1)
            profiles.add(tuple(sorted(ds)))
            # Named corridors on one representative per core. At most one
            # length-1 corridor in each parallel class; loops have length 3 or 4.
            mult = (1 << sum(A[i][i] for i in range(n))) * prod(
                (p+2) << (p-1) for i in range(n) for p in A[i][i+1:] if p)
            assignments += mult
            upper = sum((d+2)*Q//2 - isqrt(2*d*Q*Q) for d in ds)
            if upper > max(ds)*Q:
                survivors += mult
            for B in splits(A):
                key = canonical(B)
                if key not in nxt:
                    nxt[key] = B
        level = nxt.values()
    print("rank", k, "cores by order", by_order, "total", sum(by_order),
          "degree profiles", len(profiles), "legal named assignments", assignments,
          "not excluded by whole-core screen", survivors, flush=True)
```
