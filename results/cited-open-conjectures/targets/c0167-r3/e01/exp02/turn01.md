```python
from collections import Counter
from itertools import combinations, permutations
from math import comb, isqrt
import numpy as np

S = 10**10
cycle = [(i, (i + 1) % 5) for i in range(5)]
rows = []

def evaluate(k, h, r, chord, leaves, weight):
    edges = cycle + ([(0, 2)] if chord else [])
    adj = [[0] * 5 for _ in range(5)]
    for i, j in edges:
        adj[i][j] = adj[j][i] = 1
    base = list(map(sum, adj))
    d = [a + b for a, b in zip(base, leaves)]

    # R = sum_p counts[p]/sqrt(p), counting each line edge at its unique source endpoint.
    counts = Counter()
    for i, z in enumerate(leaves):
        core = [d[i] + d[j] - 2 for j in range(5) if adj[i][j]]
        for a, b in combinations(core, 2):
            counts[a*b] += 1
        if z:
            for a in core:
                counts[a*(d[i]-1)] += z
        if z >= 2:
            counts[(d[i]-1)**2] += comb(z, 2)
    m = sum(counts.values())
    assert m == sum(comb(a, 2) for a in d)
    Rlo = Rhi = 0
    for p, c in counts.items():
        a = isqrt((S*c)**2 // p)
        Rlo += a
        Rhi += a + (a*a*p != (S*c)**2)

    # Floating point only proposes endpoints; integer inertia certifies each endpoint.
    hubs = [i for i in range(5) if leaves[i]]
    Q = np.eye(5 + len(hubs))
    Q[:5, :5] = np.array(adj) + np.diag(d)
    for j, i in enumerate(hubs, 5):
        Q[i, j] = Q[j, i] = np.sqrt(leaves[i])
    seeds = np.linalg.eigvalsh(Q)[-2:][::-1] - 2

    def above(x):
        # q=x/S; multiply the leaf Schur complement by S*(T-S)>0, T=S*(q+2).
        T = x + 2*S
        assert T > S
        f = S*(T-S)
        M = [[f*a for a in row] for row in adj]
        for i in range(5):
            M[i][i] = f*base[i] - T*(T-S) + S*T*leaves[i]
        prev, pos = 1, 0
        for i in range(5):
            pivot = M[i][i]  # next leading principal determinant, by Bareiss elimination
            if not pivot:
                return None
            pos += (pivot > 0) == (prev > 0)
            for u in range(i+1, 5):
                for v in range(i+1, 5):
                    M[u][v] = (pivot*M[u][v] - M[u][i]*M[i][v]) // prev
            prev = pivot
        return pos

    bounds = []
    for rank, seed in enumerate(seeds, 1):
        center = round(float(seed)*S)
        ends = []
        for sign in (-1, 1):
            step = 2
            while True:
                x = center + sign*step
                npos = above(x)
                if npos is not None and (npos >= rank) == (sign == -1):
                    ends.append(x)
                    break
                step *= 2
        bounds.append(tuple(ends))
    (L1, U1), (L2, U2) = bounds
    assert min(L1, L2) > 0
    gap = (Rlo-U2-S, Rhi-L2-S)
    trace = (2*m*S*S-U1**2-(U2+S)**2, 2*m*S*S-L1**2-(L2+S)**2)
    return dict(key=(k,h,r,chord,leaves), weight=weight, m=m, gap=gap, trace=trace,
                R=(Rlo,Rhi), eig=bounds, terms=sorted(counts.items()))

for k in (8, 32, 128, 512):
    for h in (0, 1, 2):
        for r in (1, isqrt(k), k//2):
            for chord in (False, True):
                # Rotations move any chord to 0--2. Then quotient by its stabilizer.
                perms = ([tuple(range(5)), tuple((2-i)%5 for i in range(5))] if chord else
                         [tuple((a+s*i)%5 for i in range(5)) for a in range(5) for s in (-1,1)])
                cases = Counter()
                for i, j, v in permutations(range(5), 3):
                    ell = [0]*5
                    ell[i], ell[j], ell[v] = k, k+h, r
                    key = min(tuple(ell[u] for u in perm) for perm in perms)
                    cases[key] += 5 if chord else 1
                for leaves, weight in cases.items():
                    rows.append(evaluate(k, h, r, chord, leaves, weight))

def min_interval(group, field):
    return tuple(min(row[field][i] for row in group) for i in (0, 1))

print("Scales: R, eigenvalues, gap use S =", S, "; trace uses S^2.")
print("Trace = 2m-lambda1^2-(lambda2+1)^2; gap = R-lambda2-1.")
print("Representatives:", len(rows), "labelled parameter choices:", sum(x["weight"] for x in rows))
for k in (8, 32, 128, 512):
    g = [x for x in rows if x["key"][0] == k]
    print("k", k, "min gap interval", min_interval(g,"gap"), "min trace interval",
          min_interval(g,"trace"), "certified trace crossings", sum(x["trace"][1]<0 for x in g))
for field in ("gap", "trace"):
    best = min(rows, key=lambda x:x[field][1])
    print("Closest by", field, best)
    print("Possibly nonpositive", field, sum(x[field][0]<=0 for x in rows),
          "certified negative", sum(x[field][1]<0 for x in rows))
crossings = [x for x in rows if x["trace"][1]<0]
if crossings:
    print("Minimum direct gap among trace crossings:", min_interval(crossings,"gap"))
hits = [x for x in rows if x["gap"][1]<0]
if hits:
    print("Counterexample with rational separator q/S, q = Rhi-S:", hits[0])
```
