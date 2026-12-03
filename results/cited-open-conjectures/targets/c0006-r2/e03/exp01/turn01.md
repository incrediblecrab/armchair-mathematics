```python
from itertools import combinations, permutations, product, chain
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Glucose3, Minisat22

start = monotonic()
V = range(27)
def sorted_sets(k):
    return np.fromiter(chain.from_iterable(combinations(V, k)), dtype=np.uint8,
                       count=k * comb(27, k)).reshape(-1, k)

S7 = sorted_sets(7)
zig = (0, 6, 1, 5, 2, 4, 3)
path = tuple(zip(zig, zig[1:]))

def encode(d):
    blocks = []
    pos = 0
    for t in d:
        blocks.append(range(pos, pos + 6 - t))
        pos += 6 - t
    assert pos == 27
    # Positive variable = red; 0 = fixed blue; -1 = fixed red.
    E = np.full((27, 27), -1, dtype=np.int16)
    for B in blocks:
        E[np.ix_(B, B)] = 0
    pairs = []
    for i, B in enumerate(blocks):
        for u, v in product(B, blocks[(i + 1) % 5]):
            pairs.append((u, v))
            E[u, v] = E[v, u] = len(pairs)
    cycles = [tuple(-int(E[x[i], x[(i+1) % 5]]) for i in range(5))
              for x in product(*blocks)]
    assert len(cycles) == prod(map(len, blocks))
    s = S7[E[S7[:, 0], S7[:, 6]] >= 0]
    rows = np.column_stack([E[s[:, i], s[:, j]] for i, j in path])
    rows = rows[np.all(rows >= 0, axis=1)]
    rows.sort(axis=1)
    paths = {tuple(v for v in row if v) for row in rows.tolist()}
    # A shorter positive clause contained in a longer one implies it.
    minimal = set()
    for c in sorted(paths, key=lambda x: (len(x), x)):
        if not any(sub in minimal for k in range(len(c)) for sub in combinations(c, k)):
            minimal.add(c)
    return blocks, pairs, cycles, sorted(paths), sorted(minimal), len(rows)

def check_rup(original, trace):
    # Ignore deletions: keeping already verified consequences is sound for RUP.
    with Minisat22(bootstrap_with=original) as chk:
        n = 0
        for line in chain(trace, ["0"]):
            if line.startswith("d"):
                continue
            c = list(map(int, line.split()))
            assert c.pop() == 0
            ok, _ = chk.propagate(assumptions=[-v for v in c])
            if ok:
                return False, n, c
            n += 1
            if not c or chk.add_clause(c, no_return=False) is False:
                return True, n, None
    raise AssertionError("no contradiction")

def certify_model(blocks, pairs, model):
    R = np.ones((27, 27), dtype=bool)
    for B in blocks:
        R[np.ix_(B, B)] = False
    positive = {v for v in model if v > 0}
    for v, (i, j) in enumerate(pairs, 1):
        R[i, j] = R[j, i] = v in positive
    a,b,c,d,e = sorted_sets(5).T
    red = int(np.count_nonzero(R[a,b] & R[b,c] & R[c,d] & R[d,e] & R[a,e]))
    a,b,c,d,e,f,g = S7.T
    blue = int(np.count_nonzero(~(R[a,g] | R[b,g] | R[b,f] | R[c,f] | R[c,e] | R[d,e])))
    print("Independent all-subset counts: red MC5 =", red, "blue AP7 =", blue, flush=True)
    assert (red, blue) == (0, 0)
    print("Red edge list (1-based); all unlisted edges blue:",
          [(i+1, j+1) for i,j in combinations(V, 2) if R[i,j]], flush=True)

totals = Counter()
for partition in [(3,0,0,0,0), (2,1,0,0,0), (1,1,1,0,0)]:
    batch = Counter()
    # Test the previously unresolved orders first within each partition.
    for d in sorted(set(permutations(partition)), key=lambda d: (not d[-1], d)):
        blocks, pairs, cycles, paths, minimal, raw = encode(d)
        with Glucose3(bootstrap_with=cycles + minimal, with_proof=True) as sat:
            sat.conf_budget(18000)
            res = sat.solve_limited()
            if res is True:
                print("SAT sizes =", tuple(map(len, blocks)), flush=True)
                certify_model(blocks, pairs, sat.get_model())
                raise SystemExit
            if res is None:
                status, detail = "UNKNOWN", sat.accum_stats()["conflicts"]
            else:
                verified, steps, bad = check_rup(cycles + paths, sat.get_proof() or [])
                status = "UNSAT-RUP" if verified else "UNSAT-unchecked"
                detail = steps if verified else (steps, bad)
        print("d", d, "vars", len(pairs), "cycles", len(cycles),
              "AP(unblocked/distinct/minimal)", (raw, len(paths), len(minimal)),
              status, detail, flush=True)
        batch[status] += 1
        totals[status] += 1
    print("partition", partition, dict(batch), flush=True)
print("TOTAL", dict(totals), "seconds", round(monotonic()-start, 2), flush=True)
```
