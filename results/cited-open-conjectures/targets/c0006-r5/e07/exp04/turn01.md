```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import comb
from time import monotonic

import numpy as np
from pysat.solvers import Solver

start = monotonic()
MC = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))
AP = ((0, 5), (1, 5), (1, 4), (2, 4), (2, 3))
W = np.zeros((28, 28), dtype=bool)
for i, j in combinations(range(1, 28), 2):
    W[i, j] = W[j, i] = j - i < 5
for i, js in {
    1: (25, 26), 2: (7, 8), 3: (8,), 4: (6, 7, 8, 25, 26),
    5: (6, 7, 8, 9, 25, 26), 21: (25, 27),
    22: (25, 26, 27), 23: (25, 26),
}.items():
    for j in js:
        W[i, j] = W[j, i] = not W[i, j]

@lru_cache(None)
def subsets(n, k):
    return np.array(list(combinations(range(n), k)), dtype=np.int16)

def counts(B):
    q = subsets(len(B), 6)
    return tuple(int(np.count_nonzero(np.logical_and.reduce([
        B[q[:, i], q[:, j]] == blue for i, j in edges
    ]))) for edges, blue in ((MC, False), (AP, True)))

def certified_output(B):
    blue = {(i+1, j+1) for i, j in combinations(range(28), 2) if B[i, j]}
    r = p = checked = 0
    for a, b, c, d, e, f in combinations(range(1, 29), 6):
        checked += 1
        r += blue.isdisjoint(((a,b), (b,c), (c,d), (d,e), (e,f), (a,f)))
        p += all(x in blue for x in ((a,f), (b,f), (b,e), (c,e), (c,d)))
    assert (checked, r, p) == (comb(28, 6), 0, 0)
    print("COUNTEREXAMPLE: N=28; blue pairs =", sorted(blue),
          "; all others red; sextuples, red MC6, blue AP6 =", (checked, r, p),
          flush=True)

def search(order):
    B = W[np.ix_(order, order)]
    n, t = len(order), 28 - len(order)
    E = np.zeros((28, 28), dtype=np.int32)
    v = 0
    for i, j in combinations(range(28), 2):
        if j >= n:
            v += 1
            E[i, j] = E[j, i] = v
    assert v == (53 if t == 2 else 78)
    # A[z,i] means fresh vertex z follows old vertex i.
    A = np.arange(v+1, v+1+t*n, dtype=np.int32).reshape(t, n)

    def install(solver, stars):
        h = len(stars)
        oldsets = subsets(n, 6-h)
        for slots in combinations(range(6), h):
            fresh = dict(zip(slots, stars))
            old = {x: j for j, x in enumerate(i for i in range(6) if i not in fresh)}
            for edges, sign in ((MC, 1), (AP, -1)):
                keep = np.ones(len(oldsets), dtype=bool)
                for x, y in edges:
                    if x in old and y in old:
                        keep &= (B[oldsets[:, old[x]], oldsets[:, old[y]]] == (sign < 0))
                q = oldsets[keep]
                if not len(q):
                    continue
                cols = []
                for x, z in fresh.items():
                    k = sum(y < x for y in old)
                    if k:
                        cols.append(-A[z, q[:, k-1]])
                    if k < 6-h:
                        cols.append(A[z, q[:, k]])
                vertices = [n+fresh[x] if x in fresh else q[:, old[x]] for x in range(6)]
                for x, y in edges:
                    if x in fresh or y in fresh:
                        lit = sign * E[vertices[x], vertices[y]]
                        cols.append(np.broadcast_to(lit, (len(q),)))
                rows = np.column_stack(cols)
                rows.sort(axis=1)
                packed = rows.view(np.dtype((np.void, rows.dtype.itemsize * rows.shape[1])))
                idx = np.unique(packed.ravel(), return_index=True)[1]
                solver.append_formula(rows[idx].tolist())

    def assumptions(gaps):
        out = []
        for z, g in enumerate(gaps):
            if g:
                out.append(int(A[z, g-1]))
            if g < n:
                out.append(-int(A[z, g]))
        return out

    stats = []
    with Solver(name="g4") as sol:
        for z in range(t):
            for i in range(n-1):
                sol.add_clause([-int(A[z, i+1]), int(A[z, i])])
            if z:
                for i in range(n):
                    sol.add_clause([-int(A[z-1, i]), int(A[z, i])])
        live = {()}
        for h in range(1, t+1):
            trials = [g for g in combinations_with_replacement(range(n+1), h)
                      if all(g[:i]+g[i+1:] in live for i in range(h))]
            live = set()
            if trials:
                for k in range(h):
                    for prev in combinations(range(h-1), k):
                        install(sol, prev+(h-1,))
                for g in trials:
                    if not sol.solve(assumptions=assumptions(g)):
                        continue
                    live.add(g)
                    if h == t:
                        model = set(sol.get_model())
                        colors = np.zeros((28, 28), dtype=bool)
                        colors[:n, :n] = B
                        for i, j in combinations(range(28), 2):
                            if j >= n:
                                colors[i, j] = colors[j, i] = int(E[i, j]) in model
                        seq = []
                        for i in range(n+1):
                            seq.extend(n+z for z in range(t) if g[z] == i)
                            if i < n:
                                seq.append(i)
                        print("old order =", order, "fresh gaps =", g, flush=True)
                        certified_output(colors[np.ix_(seq, seq)])
                        return True
            stats.append((comb(n+h, h), len(trials), len(live)))
    print("  (all placements, after deletion pruning, SAT) by star count:",
          stats, "elapsed", round(monotonic()-start, 1), flush=True)
    return False

def run():
    assert counts(W[1:, 1:]) == (0, 0)
    for deleted in ((6,), (6, 14)):
        core = [i for i in range(1, 28) if i not in deleted]
        good = []
        for direction in (1, -1):
            seq = core[::direction]
            for k in range(len(seq)):
                order = seq[k:]+seq[:k]
                r, p = counts(W[np.ix_(order, order)])
                assert r == 0
                if p == 0:
                    good.append((direction, order))
        print("deleted", deleted, "AP-free cuts (direction, first old label):",
              [(s, o[0]) for s, o in good], "of", 2*len(core), flush=True)
        for s, o in good:
            print("search", deleted, s, o[0], flush=True)
            if search(o):
                return
    print("EXHAUSTED both deletion families", flush=True)

run()
```
