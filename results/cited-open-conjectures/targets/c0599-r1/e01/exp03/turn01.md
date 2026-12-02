```python
from collections import Counter
from itertools import combinations
from math import lcm
from fractions import Fraction
import networkx as nx
import sympy as sp

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def connected(a):
    seen = frontier = 1
    while frontier:
        neighbors = 0
        for b in bits(frontier):
            neighbors |= a[b.bit_length() - 1]
        frontier = neighbors & ~seen
        seen |= frontier
    return seen == (1 << len(a)) - 1

# Exact canonical labeling by equitable refinement and individualization.
def canonical(a):
    q = len(a)
    def search(P):
        while True:
            new = []
            for cell in P:
                if cell & (cell - 1) == 0:
                    new.append(cell)
                    continue
                groups = {}
                for b in bits(cell):
                    row = a[b.bit_length() - 1]
                    key = tuple((row & c).bit_count() for c in P)
                    groups[key] = groups.get(key, 0) | b
                new.extend(groups[key] for key in sorted(groups))
            if len(new) == len(P):
                break
            P = new
        choices = [(c.bit_count(), j) for j, c in enumerate(P) if c & (c - 1)]
        if not choices:
            return tuple(sum(1 << j for j, c in enumerate(P) if a[b.bit_length()-1] & c)
                         for b in P)
        _, j = min(choices)
        cell = P[j]
        keys, tried = [], []
        for b in bits(cell):
            i = b.bit_length() - 1
            # Interchanging twins fixes the rest of the partition.
            if any(not ((a[i] ^ a[h]) & ~(b | (1 << h))) for h in tried):
                continue
            tried.append(i)
            keys.append(search(P[:j] + [b, cell ^ b] + P[j+1:]))
        return min(keys)
    return search([(1 << q) - 1])

graphs = {q: [] for q in range(1, 9)}
parents = []
for G in nx.graph_atlas_g():
    q = len(G)
    if not q:
        continue
    a = tuple(sum(1 << j for j in G[i]) for i in range(q))
    if connected(a):
        graphs[q].append(a)
    if q == 7:
        parents.append(a)

# Deleting a minimum-degree vertex of any 8-vertex graph leaves an atlas parent,
# possibly disconnected. Try every neighborhood for that deleted vertex.
eight = set()
for a in parents:
    degrees = [x.bit_count() for x in a]
    for s in range(1, 128):
        d = s.bit_count()
        if any(degrees[i] + ((s >> i) & 1) < d for i in range(7)):
            continue
        h = tuple(a[i] | (((s >> i) & 1) << 7) for i in range(7)) + (s,)
        if connected(h):
            eight.add(canonical(h))
graphs[8] = sorted(eight)
counts = [len(graphs[q]) for q in range(1, 9)]
assert counts == [1, 1, 2, 6, 21, 112, 853, 11117], counts
print("connected quotient counts by order:", counts, flush=True)

best = {}
params = set()
for q in range(1, 9):
    stats = Counter()
    for a in graphs[q]:
        closed = [v | (1 << i) for i, v in enumerate(a)]
        if len(set(closed)) < q:
            continue
        stats["distinct_closed"] += 1
        # A strict inclusion makes equality of the two positive weighted sums impossible.
        if any(x != y and x & y == x for x in closed for y in closed):
            continue
        M = sp.Matrix([[(x >> j) & 1 for j in range(q)] + [1] for x in closed])
        S, piv = M.rref()
        if q in piv or q - len(piv) > 1:
            continue
        free = sorted(set(range(q)) - set(piv))
        A, B = [sp.S.Zero] * q, [sp.S.Zero] * q
        if free:
            B[free[0]] = sp.S.One
        for i, j in enumerate(piv):
            A[j] = S[i, q]
            if free:
                B[j] = -S[i, free[0]]
        # All solutions are w=A*k+B*t. Symmetry gives 1^T B=0.
        assert sum(B) == 0
        if not 2 < sum(A) < 3:
            continue
        D = lcm(*(int(x.q) for x in A + B))
        A, B = [int(x*D) for x in A], [int(x*D) for x in B]
        paths = [(i,j,h) for i,j,h in combinations(range(q), 3)
                 if ((a[i] >> j) & 1) + ((a[i] >> h) & 1) + ((a[j] >> h) & 1) == 2]
        used = False
        for k in range(7, 41):
            total = sum(A)*k
            if total % D:
                continue
            N = total // D
            n, r = N-k, N-2*k
            if n % 2:
                continue
            benchmark = n*r*(k-r)//2
            for t in (range(1, k+1) if free else (0,)):
                u = [x*k+y*t for x,y in zip(A,B)]
                if any(v <= 0 or v % D for v in u):
                    continue
                w = tuple(v//D for v in u)
                assert sum(w) == N and all(sum(w[i] for i in range(q) if x >> i & 1) == k
                                           for x in closed)
                nu = sum(w[i]*w[j]*w[h] for i,j,h in paths)
                gap = nu - benchmark
                stats["weights_nullity_" + str(len(free))] += 1
                stats["wins"] += int(gap < 0)
                stats["ties"] += int(gap == 0)
                params.add((k,n))
                used = True
                edges = tuple((i,j) for i,j in combinations(range(q),2) if a[i] >> j & 1)
                rec = (k,q,n,r,N,edges,w,nu,benchmark)
                metrics = [("smallest_gap",gap), ("smallest_ratio",Fraction(nu,benchmark))]
                if gap < 0:
                    metrics.append(("smallest_winning_k",k))
                for label,metric in metrics:
                    entry = (metric,rec)
                    if label not in best or entry < best[label]:
                        best[label] = entry
        if used:
            stats["feasible_quotients_nullity_" + str(len(free))] += 1
    print("q =", q, dict(stats), flush=True)

def direct_nu(rows):
    return sum((rows[i] & rows[j]).bit_count() for i,j in combinations(range(len(rows)),2)
               if not (rows[i] >> j & 1))

print("distinct (k,n) tested with feasible weights:", len(params))
for label,(metric,rec) in best.items():
    k,q,n,r,N,edges,w,nu,benchmark = rec
    classes = [i for i in range(q) for _ in range(w[i])]
    H = [0]*N
    for i,j in combinations(range(N),2):
        x,y = classes[i],classes[j]
        if x == y or (x,y) in edges:
            H[i] |= 1 << j
            H[j] |= 1 << i
    # Build the optimal base as the complement of r cyclic bipartite matchings,
    # then pad with K_k. Independently count paths by their nonadjacent endpoints.
    half = n//2
    P = [((1 << n)-1) ^ (1 << i) for i in range(n)]
    for i in range(half):
        for s in range(r):
            j = half + (i+s) % half
            P[i] ^= 1 << j
            P[j] ^= 1 << i
    P.extend(((((1 << k)-1) << n) ^ (1 << j)) for j in range(n,N))
    assert {x.bit_count() for x in H+P} == {k-1}
    assert (direct_nu(H),direct_nu(P)) == (nu,benchmark)
    print(label, metric, "verified (k,q,n,r,N,edges,w,nu,padded_nu) =", rec)
```
