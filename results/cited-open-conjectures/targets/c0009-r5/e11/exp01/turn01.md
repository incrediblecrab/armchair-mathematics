```python
from itertools import combinations, islice
from collections import Counter, defaultdict
from functools import lru_cache

N = 28
V = range(N)
old = list(range(8)) + list(range(7, 27))
labels = [str(x) for x in old]
labels[7:9] = ["7a", "7b"]

def interval(a, b):
    return set(range(a, b + 1))

rows = [set() for _ in range(27)]
rows[0] = rows[2] = interval(12, 26)
rows[1] = interval(7, 19) | {24, 26}
rows[3] = rows[5] = rows[6] = interval(7, 19) | {22, 24, 26}
rows[4] = interval(12, 24) | {26}
rows[7] = interval(15, 26)
rows[8] = {15, 16} | interval(18, 26)
rows[9] = {17} | interval(19, 26)
rows[10] = interval(18, 26)
rows[11] = {15} | interval(18, 26)
rows[12] = rows[13] = rows[14] = interval(20, 26)
for i in range(15, 20):
    rows[i] = {20, 21, 23, 25}
assert sum(map(len, rows)) == 199
base = frozenset((i, j) for i, j in combinations(V, 2) if old[j] in rows[old[i]]) | {(4, 26)}

def cycle_edges(t):
    i, j, k, l = t
    return frozenset(((i, j), (j, k), (k, l), (i, l)))

fours = [(t, cycle_edges(t)) for t in combinations(V, 4)]
assert len(fours) == 20475

def names(t):
    return tuple(labels[i] for i in t)

def orientation_counts(blue):
    @lru_cache(None)
    def paths(i, j, n):
        a, b = sorted((i, j))
        if (a, b) in blue:
            return 0
        if n == 2:
            return 1
        return sum(paths(j, k, n-1) for k in range(a+1, b))
    return tuple(sum(paths(j, i, 9) if rev else paths(i, j, 9)
                     for i, j in combinations(V, 2)) for rev in (False, True))

def one_red_path(blue):
    # L[i][j] starts at i, R[i][j] at j; each stays within [i,j].
    L = [[None]*N for _ in V]
    R = [[None]*N for _ in V]
    for i in V:
        L[i][i] = R[i][i] = (i,)
    for d in range(1, N):
        for i in range(N-d):
            j = i+d
            p, q = L[i][j-1], R[i+1][j]
            L[i][j], R[i][j] = p, q
            if (i, j) not in blue:
                if len(q) == 8:
                    return (i,) + q
                if len(p) == 8:
                    return (j,) + p
                if len(q)+1 > len(p):
                    L[i][j] = (i,) + q
                if len(p)+1 > len(q):
                    R[i][j] = (j,) + p
    return None

def certify(blue):
    import numpy as np
    B = np.zeros((N, N), dtype=bool)
    for i, j in blue:
        B[i, j] = B[j, i] = True
    totals = [0, 0, 0]
    checked = []
    for size in (9, 4):
        it = combinations(V, size)
        n = 0
        while batch := list(islice(it, 65536)):
            s = np.array(batch, dtype=np.int16)
            n += len(s)
            if size == 9:
                for h, order in enumerate(((0,8,1,7,2,6,3,5,4), (8,0,7,1,6,2,5,3,4))):
                    keep = np.ones(len(s), dtype=bool)
                    for a, b in zip(order, order[1:]):
                        keep &= ~B[s[:,a], s[:,b]]
                    totals[h] += int(keep.sum())
            else:
                totals[2] += int((B[s[:,0],s[:,1]] & B[s[:,1],s[:,2]] &
                                  B[s[:,2],s[:,3]] & B[s[:,0],s[:,3]]).sum())
        checked.append(n)
    print("CERTIFICATE: numeric labels 0..27, larger blue neighbors:",
          [[j for j in range(i+1,N) if B[i,j]] for i in V])
    print("subset denominators", checked, "F,R,C", totals, flush=True)
    assert checked == [6906900, 20475] and totals == [0, 0, 0]

print("base blue edges, F,R,C:", len(base), *orientation_counts(base),
      sum(E <= base for _, E in fours), flush=True)

def local(partner):
    fixed = frozenset(((7, 9), partner))
    start = base | fixed
    cycles = [(t, E) for t, E in fours if E <= start]
    print("\nfixed blue:", [names(e) for e in sorted(fixed)], "initial F,R,C:",
          *orientation_counts(start), len(cycles), flush=True)
    assert all(E & fixed for _, E in cycles)
    # Lossless cycle enumeration: each row (J,K,I,D) denotes all (i,J,K,d)
    # for i in I, d in D, using the original labels with 7a < 7b.
    frames = defaultdict(lambda: defaultdict(list))
    for (i,j,k,d), _ in cycles:
        frames[j,k][i].append(d)
    for (j,k), frame in sorted(frames.items()):
        groups = defaultdict(list)
        for i, ds in frame.items():
            groups[tuple(ds)].append(i)
        for ds, starts in groups.items():
            print("cycles", labels[j], labels[k], names(starts), names(ds))
    assert one_red_path(start) is None
    stats = Counter()
    seen = set()
    @lru_cache(maxsize=16384)
    def obstruction(removed):
        return one_red_path(start - removed)

    def visit(removed):
        if removed in seen:
            return None
        seen.add(removed)
        stats["path_free_states"] += 1
        stats["max_deletions"] = max(stats["max_deletions"], len(removed))
        best = None
        for t, E in cycles:
            if not removed.isdisjoint(E):
                continue
            good, bad = [], []
            for e in sorted(E - fixed):
                p = obstruction(removed | {e})
                if p is None:
                    good.append(e)
                else:
                    bad.append((e,p))
            if best is None or len(good) < len(best[1]):
                best = (t, good, bad)
            if not good:
                break
        if best is None:
            return start - removed
        t, good, bad = best
        if not removed:
            print("root branch cycle", names(t), "safe deletions", [names(e) for e in good],
                  "blocked deletions and red paths", [(names(e), names(p)) for e,p in bad],
                  flush=True)
        stats["pruned_children_on_chosen_cycles"] += len(bad)
        if not good:
            stats["blocked_cycles_at_leaves"] += 1
        for e in good:
            sol = visit(removed | {e})
            if sol is not None:
                return sol
        return None

    sol = visit(frozenset())
    print("deletion-only result", "UNSAT" if sol is None else "WITNESS",
          dict(stats), flush=True)
    if sol is not None:
        certify(sol)
    return sol is not None

outcomes = [local(p) for p in ((9,13), (10,12))]
print("local witnesses:", outcomes, flush=True)
```
