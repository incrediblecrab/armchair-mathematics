```python
from itertools import permutations
from math import comb
import numpy as np

P = list(permutations(range(4)))
idx = {p: i for i, p in enumerate(P)}
mul = [[idx[tuple(p[i] for i in q)] for q in P] for p in P]
inv = [row.index(0) for row in mul]
conj = [[mul[mul[h][g]][inv[h]] for g in range(24)] for h in range(24)]
units = [(1 << g) | (1 << inv[g]) for g in range(1, 24) if g <= inv[g]]
ds = [0]
for u in units:
    ds += [d | u for d in ds]
ds = sorted(d for d in ds if d.bit_count() == 9)
seen, reps = set(), []
for d in ds:
    if d not in seen:
        orbit = {sum(1 << c[g] for g in range(1, 24) if d >> g & 1) for c in conj}
        reps.append((d, len(orbit)))
        seen.update(orbit)
assert len(reps) == 346 and len(seen) == len(ds) == 6154

# The first sweep located all five failures in the last 16 representatives.
# Both rare passing outcomes have conjugacy weight four; test every such D.
targets = sorted(set(reps[-16:]) | {(d, w) for d, w in reps if w == 4})
full = (1 << 24) - 1
pop = np.array([0], dtype=np.uint8)
for _ in range(24):
    pop = np.concatenate((pop, pop + 1))
halves = np.flatnonzero(pop == 12).astype(np.int32)
del pop
assert len(halves) == comb(24, 12) and np.array_equal(full ^ halves, halves[::-1])

def check(d, weight):
    adj = [[x != y and not (d >> mul[inv[x]][y] & 1) for y in range(24)]
           for x in range(24)]
    assert all(sum(row) == 14 for row in adj)
    # Independent DP on every actual subset, without any orbit maps.
    # In a set with largest vertex x, sum over its smaller partners y.
    # Even on the full vertex set the count is at most 23!!, which fits.
    p = np.zeros(1 << 24, dtype=np.uint64)
    p[0] = 1
    for x in range(24):
        b = 1 << x
        for y in range(x):
            if adj[x][y]:
                q = 1 << y
                src = p[:b].reshape(-1, 2, q)
                dst = p[b:2*b].reshape(-1, 2, q)
                dst[:, 1, :] += src[:, 0, :]
    assert p[full] > 0
    a = p[halves]
    ok = a != 0
    mismatch = int(np.count_nonzero(ok != ok[::-1]))
    name = f"{d:06x}"
    if mismatch:
        i = int(np.flatnonzero(ok & ~ok[::-1])[0])
        print("FAIL D, weight, mismatched 12-sets, S, p(S), p(V-S):",
              name, weight, mismatch, f"{int(halves[i]):06x}", int(a[i]), 0)
        return "fail", 0
    unmatched = int(np.count_nonzero(~ok))
    if unmatched:
        i = int(np.flatnonzero(~ok)[0])
        print("PASS WITH UNMATCHED HALVES D, weight, unmatched 12-sets, S, V-S:",
              name, weight, unmatched, f"{int(halves[i]):06x}", f"{int(halves[-1-i]):06x}")
    witnessed = []
    missing = []
    for g in range(1, 24):
        if g > inv[g] or not adj[0][g]:
            continue
        edge = 1 | (1 << g)
        rows = np.flatnonzero(((halves & edge) == edge) & ok & ok[::-1])
        through = p[halves[rows] ^ edge]
        hits = rows[a[rows] == through]
        if len(hits):
            i = int(hits[0])
            s = int(halves[i])
            witnessed.append(g)
            print("FORCED D, weight, {g,g^-1}, number of witnessing halves for {0,g},"
                  " S, p(S), p(S-{0,g}), p(V-S):",
                  name, weight, (g, inv[g]), len(hits), f"{s:06x}",
                  int(p[s]), int(p[s ^ edge]), int(p[full ^ s]))
        else:
            missing.append(g)
    if witnessed:
        print("D members:", [g for g in range(24) if d >> g & 1],
              "missing class representatives:", missing)
    return ("paired-unmatched" if unmatched else "all-matched"), len(witnessed)

results = [(d, w, *check(d, w)) for d, w in targets]
failed = [(f"{d:06x}", w) for d, w, status, _ in results if status == "fail"]
assert len(failed) == 5 and sum(w for _, w in failed) == 40
assert sum(w for _, w, status, _ in results if status == "paired-unmatched") == 4
assert sum(w*c for _, w, _, c in results) == 4
print("Direct checks:", len(targets), "representatives; all exceptional outcomes accounted for.")
```
