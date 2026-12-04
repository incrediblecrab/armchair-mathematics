```python
import itertools
import math
import random
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np

rng = random.Random(261123782)
small = (-2, -1, 1, 2)
m = 10
N = 3**m
h = np.arange(N, dtype=np.int64)
owner = [sum((1 << t) * ((h // 3**t) % 3 == i) for t in range(m))
         for i in range(3)]

# Layout tuple: positive and negative endpoints at scale 32, then at 1024.
layouts = defaultdict(list)
for a, b, c, d in itertools.combinations(range(m), 4):
    for p, n in ((a, b), (b, a)):
        for q, k in ((c, d), (d, c)):
            L = (p, n, q, k)
            for key in ((None, None), (p, None), (None, q), (p, q)):
                layouts[key].append(L)

@lru_cache(maxsize=4096)
def row_histories(i, row):
    own = np.zeros(1, dtype=np.int32)
    repair = own.copy()
    valid = np.ones(1, dtype=bool)
    total = 0
    for v in row:
        total += v
        own = np.concatenate((own, own + v))
        repair = np.concatenate((np.maximum(repair, v), np.maximum(repair, -v)))
        valid = np.tile(valid, 2) & (3 * (own + repair) >= total)
    return int.from_bytes(np.packbits(valid[owner[i]], bitorder="little").tobytes(),
                          "little")

def survivors(U):
    return row_histories(0, U[0]) & row_histories(1, U[1]) & row_histories(2, U[2])

def generate(mode):
    base = rng.choice(layouts[None, None])
    if rng.random() < 0.35:
        base = rng.choice([L for L in layouts[None, None] if min(L[:2]) >= 3])
    pos = (base[0], base[2])
    LL = [base]
    for _ in range(2):
        prob = (0.0, 0.72, 1.0)[mode]
        key = tuple(p if rng.random() < prob else None for p in pos)
        LL.append(rng.choice(layouts[key]))
    positives = {j for p, n, q, k in LL for j in (p, q)}
    negatives = [j for p, n, q, k in LL for j in (n, k)]
    eligible = [j for j in range(m) if j not in positives]
    forced = sorted(eligible, key=lambda j: negatives.count(j) + rng.random(),
                    reverse=True)[:2]
    common = [rng.choice((-1, 1)) for _ in range(m)]
    for j in negatives:
        common[j] = -1
    for j in positives:
        common[j] = 1
    U = []
    for L in LL:
        r = [(-1 if j in forced else
              common[j] if rng.random() < 0.8 else rng.choice((-1, 1)))
             * rng.choice((1, 2)) for j in range(m)]
        for j, v in zip(L, (32, -32, 1024, -1024)):
            r[j] = v
        U.append(tuple(r))
    return tuple(U)

def mutate(U):
    while True:
        V = [list(r) for r in U]
        i, j = rng.randrange(3), rng.randrange(m)
        op = rng.randrange(10)
        if op < 4:
            j = rng.choice([s for s, v in enumerate(V[i]) if abs(v) <= 2])
            V[i][j] = rng.choice([v for v in small if v != V[i][j]])
        elif op < 8:
            k = rng.choice([s for s in range(m) if s != j])
            for z in (range(3) if op == 7 else (i,)):
                V[z][j], V[z][k] = V[z][k], V[z][j]
        elif op == 8:
            B = rng.choice((32, 1024))
            p, n = V[i].index(B), V[i].index(-B)
            V[i][p], V[i][n] = -B, B
        else:
            sign = rng.choice((-1, 1))
            for z in range(3):
                if abs(V[z][j]) <= 2:
                    V[z][j] = sign * rng.choice((1, 2))
        if any(max(r.index(32), r.index(-32)) >= min(r.index(1024), r.index(-1024))
               for r in V):
            continue
        if sum(max(col) < 0 for col in zip(*V)) < 2:
            continue
        V = tuple(map(tuple, V))
        if V != U:
            return V

seeds = []
for mode in range(3):
    group = []
    for _ in range(2000):
        U = generate(mode)
        group.append((survivors(U).bit_count(), U))
    group.sort()
    print("baseline mode", mode, "samples", len(group), "min/median/max",
          [group[j][0] for j in (0, len(group)//2, -1)], flush=True)
    seeds.extend(group[:8])

best = min(seeds)
evaluations = 6000
for start in seeds:
    count, U = start
    local = start
    for step in range(1000):
        if best[0] == 0:
            break
        if step in (250, 500, 750):
            count, U = local
        V = mutate(U)
        new = survivors(V).bit_count()
        evaluations += 1
        if new < local[0]:
            local = new, V
        if new < best[0]:
            best = new, V
        temp = 0.055 * (1 - (step % 250)/250) + 0.001
        if new <= count or rng.random() < math.exp(-math.log(new/count)/temp):
            count, U = new, V

count, U = best
print("evaluations", evaluations, "best count", count, "matrix", U, flush=True)

# Independent literal prefix test, including closure attribution before pruning.
live = [(0, 0, 0)]
prefix_counts = [1]
for t in range(1, m+1):
    bit = 1 << (t-1)
    ok, closing = [], []
    for r in U:
        vals = r[:t]
        total = sum(vals)
        B = abs(vals[-1])
        closes = B in (32, 1024) and -vals[-1] in vals[:-1]
        closing.append(closes)
        flags = []
        for mask in range(1 << t):
            own = sum(v for j, v in enumerate(vals) if mask >> j & 1)
            repair = max([0] + [-v if mask >> j & 1 else v
                                for j, v in enumerate(vals)])
            fair = 3 * (own + repair) >= total
            if closes:
                bad_pair = (bool(mask & (1 << vals.index(-B))) and
                            not (mask & (1 << vals.index(B))))
                outside_deficit = total - 3 * (own + B) if bad_pair else None
                assert (not fair) == (bad_pair and outside_deficit > 0)
            flags.append(fair)
        ok.append(flags)
    after = []
    closure_hits = Counter()
    exclusively_closures = 0
    for prev in live:
        for i in range(3):
            masks = list(prev)
            masks[i] |= bit
            fails = [k for k in range(3) if not ok[k][masks[k]]]
            if not fails:
                after.append(tuple(masks))
            else:
                hit = tuple(k+1 for k in fails if closing[k])
                if hit:
                    closure_hits[hit] += 1
                    exclusively_closures += len(hit) == len(fails)
    if any(closing):
        print("closure t", t, "children", 3*len(live), "rejected", 3*len(live)-len(after),
              "by failing closure-agent set", dict(closure_hits),
              "with no nonclosure failure", exclusively_closures)
    live = after
    prefix_counts.append(len(live))
assert len(live) == count
print("prefix counts", prefix_counts)
if live:
    print("fair witness (1-based recipients)",
          [next(i+1 for i, mask in enumerate(live[0]) if mask >> j & 1)
           for j in range(m)])
```
