```python
from collections import Counter
from itertools import accumulate, combinations, islice, pairwise, product
import numpy as np
from pysat.solvers import Cadical195

# Keep the Boolean-product construction, with arbitrary singleton-run
# interfaces. Increase a or b by one from (7,4), at the conjectured order.
def test(a, sizes):
    b, n = len(sizes), sum(sizes)
    ends = (0, *accumulate(sizes))
    blocks = [tuple(range(i, j)) for i, j in pairwise(ends)]
    interfaces = list(pairwise(blocks)) + [(blocks[0], blocks[-1])]
    e = [[1] * n for _ in range(n)]  # 1 fixed blue; -1 fixed red
    nv = 1
    for block in blocks:
        for i, j in combinations(block, 2):
            e[i][j] = e[j][i] = -1
    for x, y in interfaces:
        for i, j in product(x, y):
            nv += 1
            e[i][j] = e[j][i] = nv  # positive variable means blue

    p = tuple(i//2 if i % 2 == 0 else a-1-i//2 for i in range(a))
    patterns = [tuple(pairwise(q)) for q in (p, tuple(a-1-i for i in p))]
    clauses = [tuple(-e[i][j] for i, j in pairwise(s + (s[0],)))
               for s in product(*blocks)]

    # First try just the red obstructions lying in two interface layers.
    # UNSAT for this weaker formula already excludes the entire size tuple.
    for x, y in interfaces:
        raw = {tuple(sorted({e[s[i]][s[j]] for i, j in pat} - {-1}))
               for s in combinations(x+y, a) for pat in patterns}
        keep = set()
        for c in sorted(raw, key=lambda t: (len(t), t)):
            if not any(t in keep for k in range(len(c)) for t in combinations(c, k)):
                keep.add(c)
        clauses.extend(sorted(keep))

    with Cadical195(bootstrap_with=clauses) as g:
        g.conf_budget(3000)
        if g.solve_limited() is False:
            return "UNSAT/local", None

        # Exact red span sweep in CNF. L and R start at the corresponding
        # extreme of [i,j]; removing it switches the required orientation.
        state = {}
        def get(side, i, j, k):
            if k > j-i+1 or k == a:
                return -1
            if k == 1:
                return 1
            return state[side, i, j, k]
        def add(*c):
            if 1 not in c:
                g.add_clause([v for v in c if v != -1])

        for d in range(1, n):
            for i in range(n-d):
                j = i+d
                for k in range(2, min(a, d+1)+1):
                    for side in (0, 1):
                        if k < a:
                            nv += 1
                            state[side, i, j, k] = nv
                    L, R = (get(side, i, j, k) for side in (0, 1))
                    add(-get(0, i, j-1, k), L)
                    add(-get(1, i+1, j, k), R)
                    add(e[i][j], -get(1, i+1, j, k-1), L)
                    add(e[i][j], -get(0, i, j-1, k-1), R)
        g.conf_budget(25000)
        status = g.solve_limited()
        if status is not True:
            return ("UNSAT/full" if status is False else "unknown"), None
        pos = {v for v in g.get_model() if v > 1}

    blue = np.array([[v == 1 or v in pos for v in row] for row in e])
    mats = [blue[np.ix_(x, y)].astype(int) for x, y in pairwise(blocks)]
    reach = mats[0]
    for mat in mats[1:]:
        reach = ((reach @ mat) != 0).astype(int)
    closing = reach == 0
    blue[np.ix_(blocks[0], blocks[-1])] = closing
    blue[np.ix_(blocks[-1], blocks[0])] = closing.T

    # Direct certificate independent of SAT and its span encoding.
    counts = [0, 0]
    it = combinations(range(n), a)
    while chunk := list(islice(it, 8192)):
        s = np.array(chunk)
        for h, pat in enumerate(patterns):
            u, v = zip(*pat)
            counts[h] += int((~blue[s[:, u], s[:, v]]).all(axis=1).sum())
    cycles = sum(all(blue[i, j] for i, j in pairwise(s+(s[0],)))
                 for s in combinations(range(n), b))
    assert counts == [0, 0] and cycles == 0
    rows = [["".join(map(str, row)) for row in mat] for mat in mats]
    return "SAT", (sizes, rows, counts, cycles)

for a, b in ((8, 4), (7, 5)):
    n = (a-1)*(2*b-1)//2
    tally = Counter()
    for sizes in product(range(1, a), repeat=b):
        if sum(sizes) != n or sizes > sizes[::-1]:
            continue
        result, witness = test(a, sizes)
        tally[result] += 1 + (sizes != sizes[::-1])
        if witness:
            print("COUNTEREXAMPLE:", (a, b, n),
                  "sizes, successive blue matrices, red orientation counts, blue cycle count:",
                  witness, flush=True)
            break
        if result == "unknown":
            print("Budget exhausted:", (a, b, n), sizes, flush=True)
    print("(a,b,n):", (a,b,n), "ordered size tuples by result:", dict(tally), flush=True)
    if tally["SAT"]:
        break
```
