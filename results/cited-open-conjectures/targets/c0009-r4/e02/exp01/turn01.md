```python
import time
from functools import lru_cache
from itertools import combinations
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
rng = np.random.default_rng(470105)
clique = (0, 2, 4, 6, 7, 32, 33, 35, 37, 39)
L = np.array([0, 6, 0, 6, 0, 6, 0, 0])
U = np.array([7, 7, 1, 7, 1, 7, 1, 7])
x = np.arange(8)
A = x[None, :] >= L[:, None]
M = x[:, None] < x[None, :]
D = x[:, None] <= U[None, :]
boundary = (A, M, M, D)
seed = np.zeros((40, 40), dtype=bool)
for p, q in combinations(range(5), 2):
    block = (boundary[p] if q == p + 1 else
             ~(A @ M @ M @ D) if (p, q) == (0, 4) else True)
    seed[8*p:8*p+8, 8*q:8*q+8] = block

def exact_counts(B):
    n = len(B)
    @lru_cache(None)
    def red(i, j, k, low):
        if B[i, j]:
            return 0
        if k == 2:
            return 1
        if low:
            return sum(red(t, j, k-1, False) for t in range(i+1, j))
        return sum(red(i, t, k-1, True) for t in range(i+1, j))
    counts = tuple(sum(red(i, j, 10, low) for i, j in combinations(range(n), 2))
                   for low in (True, False))
    blue = sum(1 for i, j, k, l, m in combinations(range(n), 5)
               if B[i, j] and B[j, k] and B[k, l] and B[l, m] and B[i, m])
    red.cache_clear()
    return counts + (blue,)

def delete(B, v):
    keep = np.arange(len(B)) != v
    return B[np.ix_(keep, keep)]

def row_masks(B):
    return [sum(1 << int(j) for j in np.flatnonzero(row)) for row in B]

def cuts(B, var):
    n = len(B)
    I = np.arange(n)[:, None]
    J = I.T
    R = (I < J) & ~B
    clauses = set()

    def forbid(walk, sign):
        c = tuple(sorted(sign * int(var[u, v]) for u, v in zip(walk, walk[1:])
                         if var[u, v]))
        assert c, ("forbidden copy entirely in the fixed core", walk)
        clauses.add(c)

    f = g = R
    left, right = {}, {}
    for k in range(3, 11):
        left[k] = np.where(g, I, -1).max(axis=0)
        right[k] = np.where(f, J, n).min(axis=1)
        f = R & (I < left[k][None, :])
        g = R & (J > right[k][:, None])
    for low_first, ends in ((True, f), (False, g)):
        for i, j in zip(*np.nonzero(ends)):
            low = low_first
            walk = []
            for k in range(10, 2, -1):
                if low:
                    walk.append(i)
                    i = left[k][j]
                else:
                    walk.append(j)
                    j = right[k][i]
                low = not low
            walk.extend((i, j) if low else (j, i))
            forbid(walk, 1)

    T = B.astype(np.int32)
    W = [None, T]
    for k in range(2, 5):
        W.append(W[-1] @ T)
    for s, e in zip(*np.nonzero(B & (W[4] != 0))):
        walk = [s]
        for k in (3, 2, 1):
            t = np.flatnonzero(B[walk[-1], :] & (W[k][:, e] != 0))[0]
            walk.append(t)
        walk.extend((e, s))
        forbid(walk, -1)
    return clauses

def extend(core, free, random_phase=False):
    n = len(core) + len(free)
    fixed = [i for i in range(n) if i not in free]
    B = np.zeros((n, n), dtype=bool)
    B[np.ix_(fixed, fixed)] = core
    edges = [(u, v) for u, v in combinations(range(n), 2) if u in free or v in free]
    u, v = np.array(edges).T
    m = len(edges)
    var = np.zeros((n, n), dtype=np.int16)
    var[u, v] = var[v, u] = np.arange(1, m+1)
    with Solver(name="g3") as sat:
        sat.add_clause([m, -m])
        if random_phase:
            sat.set_phases((np.arange(1, m+1) * rng.choice([-1, 1], m)).tolist())
        while sat.solve():
            assignment = np.array(sat.get_model()[:m])
            assert np.array_equal(abs(assignment), np.arange(1, m+1))
            B[u, v] = assignment > 0
            new = cuts(B, var)
            if not new:
                return B
            for clause in sorted(new):
                sat.add_clause(clause)
    return None

def check40(core, label):
    for gap in range(40):
        result = extend(core, (gap,))
        if result is not None:
            certificate = exact_counts(result)
            print("40-vertex candidate", label, "gap", gap, "counts", certificate,
                  "upper blue row masks, absolute bit j:", row_masks(result), flush=True)
            assert certificate == (0, 0, 0)
            return True
    return False

def experiment():
    initial = exact_counts(seed)
    print("seed counts (identity red, reflected red, blue):", initial, flush=True)
    if initial != (1, 1, 0) or any(seed[i, j] for i, j in combinations(clique, 2)):
        print("Seed reconstruction does not match the specified near miss; stopping.")
        return
    originals = [delete(seed, d) for d in clique]
    for d, core in zip(clique, originals):
        if check40(core, ("original deletion", d)):
            return
    print("Original cores: all 10 x 40 = 400 instances UNSAT;",
          "seconds", round(time.monotonic()-start, 2), flush=True)

    seen = {c.tobytes() for c in originals}
    sampled = attempts = avoiding = 0
    by_source = [0] * 10
    while sampled < 40 and attempts < 3000 and time.monotonic()-start < 245:
        h = attempts % 10
        attempts += 1
        old = int(rng.integers(39))
        offsets = [z for z in (-3, -2, -1, 1, 2, 3) if 0 <= old+z < 39]
        dest = (old + int(rng.choice(offsets)) if attempts % 4
                else int(rng.choice([z for z in range(39) if z != old])))
        moved = extend(delete(originals[h], old), (dest,), random_phase=True)
        if moved is None:
            continue
        avoiding += 1
        key = moved.tobytes()
        if key in seen:
            continue
        seen.add(key)
        assert exact_counts(moved) == (0, 0, 0)
        label = ("source deletion", clique[h], "old core rank", old, "new rank", dest)
        if check40(moved, label):
            return
        sampled += 1
        by_source[h] += 1
        if sampled % 10 == 0:
            print("Distinct moved cores with all 40 gaps UNSAT:", sampled, flush=True)
    print("Relocation attempts:", attempts, "SAT at order 39:", avoiding,
          "distinct nonoriginal cores fully tested:", sampled,
          "by source:", by_source, "additional UNSAT gaps:", 40*sampled,
          "seconds:", round(time.monotonic()-start, 2), flush=True)

experiment()
```
