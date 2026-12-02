```python
from itertools import combinations, pairwise, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4

p = (0, 6, 1, 5, 2, 4, 3)
patterns = (p, tuple(6-i for i in p))

@lru_cache(None)
def subsets(n, k):
    return np.array(list(combinations(range(n), k)), dtype=np.int16)

def instance(sizes):
    layer = np.repeat(np.arange(4), sizes)
    n = len(layer)
    blocks = [np.flatnonzero(layer == t).tolist() for t in range(4)]
    e = np.zeros((n, n), dtype=np.int16)  # 0 fixed red; -1 fixed blue
    nv = 0
    for i, j in combinations(range(n), 2):
        gap = layer[j] - layer[i]
        if gap in (1, 3):
            nv += 1
            e[i, j] = e[j, i] = nv
        elif gap == 2:
            e[i, j] = e[j, i] = -1
    s = subsets(n, 7)
    raw = set()
    for q in patterns:
        a = e[s[:, q[:-1]], s[:, q[1:]]]
        for row in a[(a >= 0).all(axis=1)].tolist():
            raw.add(tuple(sorted(set(row) - {0})))
    keep = set()
    for c in sorted(raw, key=lambda x: (len(x), x)):
        if not any(sub in keep for k in range(len(c)) for sub in combinations(c, k)):
            keep.add(c)
    cycles = [tuple(-int(e[u, v]) for u, v in ((i,j),(j,k),(k,l),(i,l)))
              for i, j, k, l in product(*blocks)]
    return sorted(keep) + cycles, e, blocks

# Independently verify UNSAT by reverse unit propagation on each proof addition.
# Keeping deleted clauses is sound because all retained clauses have been verified.
def rup(db, clause):
    true = {-x for x in clause}
    if any(-x in true for x in true):
        return True
    while True:
        before = len(true)
        for c in db:
            if any(x in true for x in c):
                continue
            free = [x for x in c if -x not in true]
            if not free:
                return True
            if len(free) == 1:
                true.add(free[0])
        if len(true) == before:
            return False

def solve(sizes):
    db, e, blocks = instance(sizes)
    with Glucose4(bootstrap_with=db, with_proof=True) as g:
        sat = g.solve()
        if not sat:
            added = 0
            for line in g.get_proof() or []:
                if line.startswith("d"):
                    continue
                nums = list(map(int, line.split()))
                assert nums[-1] == 0
                clause = tuple(nums[:-1])
                assert rup(db, clause), (sizes, clause)
                db.append(clause)
                added += 1
            assert rup(db, ()), sizes
            return False, added
        pos = {v for v in g.get_model() if v > 0}
    blue = (e == -1) | np.isin(e, list(pos))
    U, V, W = [blue[np.ix_(x, y)].astype(int) for x, y in pairwise(blocks)]
    closing = (U @ V @ W) == 0
    blue[np.ix_(blocks[0], blocks[3])] = closing
    blue[np.ix_(blocks[3], blocks[0])] = closing.T
    n = sum(sizes)
    s, t = subsets(n, 7), subsets(n, 4)
    red7 = [int((~blue[s[:, q[:-1]], s[:, q[1:]]]).all(axis=1).sum())
            for q in patterns]
    blue4 = int(blue[t, np.roll(t, -1, axis=1)].all(axis=1).sum())
    assert red7 == [0, 0] and blue4 == 0
    mats = [["".join(map(str, row)) for row in m] for m in (U, V, W)]
    return True, (mats, red7, blue4, len(s), len(t))

for n in (21, 20):
    # A layer of size >=7 already contains a red P7. Reversal exchanges the
    # two permitted red orientations and preserves the product-closure rule.
    ordered = [s for s in product(range(1, 7), repeat=4) if sum(s) == n]
    reps = [s for s in ordered if s <= s[::-1]]
    tally = Counter()
    witness = None
    for s in reps:
        sat, detail = solve(s)
        tally[sat] += 1 + (s != s[::-1])
        if sat:
            if witness is None:
                witness = (s, detail)
        else:
            print("RUP-verified UNSAT:", s, "proof additions:", detail, flush=True)
    assert sum(tally.values()) == len(ordered)
    print("n =", n, "ordered size tuples:", len(ordered), "SAT:", tally[True],
          "UNSAT:", tally[False], flush=True)
    if witness:
        print("Witness sizes; (successive blue matrices, red counts, blue count,"
              " number of 7-subsets, number of 4-subsets):", witness, flush=True)
```
