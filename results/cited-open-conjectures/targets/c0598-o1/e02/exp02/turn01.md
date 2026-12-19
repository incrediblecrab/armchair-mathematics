```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from pysat.solvers import Solver
import numpy as np

P = [v for v in product(range(3), repeat=3) if next((x for x in v if x), 0) == 1]
V = range(26)
A = [[0] * 26 for _ in V]
for i, p in enumerate(P):
    for j, a in enumerate(P, 13):
        A[i][j] = A[j][i] = int(sum(x*y for x, y in zip(p, a)) % 3 == 0)
assert len(P) == 13 and all(sum(row) == 4 for row in A)

pairs = list(combinations(range(6), 2))
edge = {ij: 1 << t for t, ij in enumerate(pairs)}
paths = {sum(edge[tuple(sorted((i, j)))] for i, j in zip(p, p[1:]))
         for p in permutations(range(6))}
assert len(paths) == 360
bad = defaultdict(list)
for b in range(32):  # Local bit 5 is zero; b^63 is the complementary assignment.
    cut = sum(edge[i, j] for i, j in pairs if ((b >> i) ^ (b >> j)) & 1)
    for path in paths:
        bad[path ^ cut].append(b)

rows, mult = [], Counter()
seed_paths = 0
for U in combinations(V, 6):
    g = sum(edge[i, j] for i, j in pairs if A[U[i]][U[j]])
    B = bad.get(g, ())
    mult[len(B)] += 1
    seed_paths += 0 in B
    if B:
        clauses = []
        for b in B:
            c = tuple(-(v+1) if b >> j & 1 else v+1 for j, v in enumerate(U))
            clauses.extend((c, tuple(-x for x in c)))
        rows.append((sum(1 << v for v in U), clauses))
assert sum(mult.values()) == 230230
print("six-sets by number of forbidden cut patterns out of 32:", sorted(mult.items()))
print("seed induced P6s:", seed_paths, "path clauses:", sum(len(cs) for _, cs in rows))

def solver_for(W):
    s = Solver(name="g4")
    s.add_clause([-1])
    for mask, cs in rows:
        if mask & ~W == 0:
            s.append_formula(cs)
    return s

full = (1 << 26) - 1
with solver_for(full) as s:
    sat = s.solve()
    print("full P6-free switch formula:", "SAT" if sat else "UNSAT", flush=True)
    if sat:
        totals = Counter()
        survivors = []
        while sat and totals["models"] < 512:
            m = {x-1 for x in s.get_model() if 1 <= x <= 26}
            N = [{v for v in V if v != u and (A[u][v] ^ ((u in m) != (v in m)))}
                 for u in V]
            seen, todo = {0}, [0]
            while todo:
                for v in N[todo.pop()] - seen:
                    seen.add(v)
                    todo.append(v)
            totals["models"] += 1
            if len(seen) == 26:
                totals["connected"] += 1
                H = [N[v] | {v} for v in V]
                if not any(len(H[i] | H[j] | H[k]) == 26 for i,j,k in combinations(V,3)):
                    totals["connected_no_dominating_triple"] += 1
                    survivors.append(hex(sum(1 << v for v in m)))
            s.add_clause([-(v+1) if v in m else v+1 for v in V])
            sat = s.solve()
        print("model totals:", dict(totals), "exhausted:", not sat)
        print("first nondominated connected cuts:", survivors[:20])
        has_models = True
    else:
        has_models = False

if not has_models:
    W = full
    for v in (x for i in reversed(range(13)) for x in (i, i+13)):
        trial = W ^ (1 << v)
        with solver_for(trial) as t:
            if not t.solve():
                W = trial
    core = [v for v in V if W >> v & 1]
    print("vertex-deletion-minimal obstruction:", core)
    print("point and line coordinates:",
          [("P" if v < 13 else "L", P[v % 13]) for v in core], flush=True)

    # Independently count paths in each switch of the obstruction. Recognize P6
    # by walking from an endpoint, without using the path-mask table or SAT.
    n = len(core)
    if n <= 20:
        counts = np.zeros((2,) * (n-1), dtype=np.int32)
        for T in combinations(range(n), 6):
            U = [core[i] for i in T]
            E = [A[U[i]][U[j]] for i, j in pairs]
            for b in range(32):
                nb = [[] for _ in T]
                for (i, j), e in zip(pairs, E):
                    if e ^ (((b >> i) ^ (b >> j)) & 1):
                        nb[i].append(j)
                        nb[j].append(i)
                if sorted(map(len, nb)) != [1,1,2,2,2,2]:
                    continue
                prev, cur = -1, next(i for i in range(6) if len(nb[i]) == 1)
                length = 1
                while (q := next((j for j in nb[cur] if j != prev), None)) is not None:
                    prev, cur = cur, q
                    length += 1
                if length != 6:
                    continue
                for c in (b, b ^ 63):
                    if T[0] == 0 and c & 1:
                        continue
                    idx = [slice(None)] * (n-1)
                    for j, i in enumerate(T):
                        if i:
                            idx[i-1] = (c >> j) & 1
                    counts[tuple(idx)] += 1
        hist = Counter(map(int, counts.ravel()))
        print("obstruction histogram (induced P6 count, normalized switches):",
              sorted(hist.items()))
        assert sum(hist.values()) == 1 << (n-1) and min(hist) > 0
```
