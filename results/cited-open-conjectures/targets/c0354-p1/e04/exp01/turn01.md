```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

import numpy as np

n = 26
ranks = np.arange(n + 1)
choices = list(product(range(10, 17), (0, 1)))
layers = [(k, m, (m + max(2, 2*k - 24) + 1)//2 + e)
          for m, e in choices for k in range(n + 1)]

def katona(s):
    d = s - s % 2
    return 2**(s-d) * sum(comb(d, j) for j in range((d-2)//2 + 1))

splits = {s: katona(s)*katona(n-s) for s in range(2, 25)}
B = max(splits.values())
print("Product benchmark:", B, "maximizing splits:", [s for s in splits if splits[s] == B])

weight = np.array([
    sum(comb(m, x)*comb(n-m, k-x)
        for x in range(max(r, k-(n-m)), min(k, m)+1))
    for k, m, r in layers
], dtype=np.int64)

@cache
def occupancies(i, other_m):
    k, m, r = layers[i]
    a, b = sorted((m, other_m))
    return np.array([
        (x, y, k-x-y) for x in range(a+1) for y in range(b-a+1)
        if 0 <= k-x-y <= n-b and (x if m == a else x+y) >= r
    ], dtype=np.int16)

live = np.flatnonzero(weight).tolist()
minimum = np.full((len(layers), len(layers)), 99, dtype=np.int16)
shortcut_disagreements = 0
for h, i in enumerate(live):
    k, m, r = layers[i]
    for j in live[:h+1]:
        l, mm, s = layers[j]
        a, b = sorted((m, mm))
        caps = np.array((a, b-a, n-b), dtype=np.int16)
        u, v = occupancies(i, mm), occupancies(j, m)
        common = np.maximum(0, u[:, None, :] + v[None, :, :] - caps).sum(axis=2)
        z = int(common.min())
        minimum[i, j] = minimum[j, i] = z
        shortcut_disagreements += (z != max(0, k+l-n, r+s-b))

rk = np.tile(ranks, len(choices))
ok = minimum >= np.maximum(2, rk[:, None] + rk[None, :] - 24)
print("Nonempty layer pairs checked, including diagonal:", len(live)*(len(live)+1)//2,
      "shortcut disagreements:", shortcut_disagreements)

def layer_ids(a, b, triple):
    # The cutpoints are the last ranks of the first and second bands.
    return ranks + 27*np.where(ranks <= a, triple[0],
                               np.where(ranks <= b, triple[1], triple[2]))

records = []
for a, b in combinations(range(11, 16), 2):
    for triple in product(range(len(choices)), repeat=3):
        ids = layer_ids(a, b, triple)
        records.append((int(weight[ids].sum()), bool(ok[np.ix_(ids, ids)].all()),
                        a, b, triple))

valid = [row for row in records if row[1]]
mixed = [row for row in valid if len({choices[t][0] for t in row[4]}) > 1]
best = max(row[0] for row in valid)
winners = [row for row in valid if row[0] == best]
print("Profiles:", len(records), "valid:", len(valid), "valid with changing m:", len(mixed))
print("Above benchmark before compatibility:", sum(row[0] > B for row in records),
      "after:", sum(row[0] > B for row in valid))
print("Valid maximum:", best, "number of attaining parameter tuples:", len(winners))
print("Winning band choices (multiplicities over cutpoints):",
      Counter(tuple(choices[t] for t in row[4]) for row in winners).most_common(25))

base = weight[27*choices.index((12, 0)) + ranks]
def describe(label, row):
    count, feasible, a, b, triple = row
    ids = layer_ids(a, b, triple)
    delta = weight[ids] - base
    active = ids[weight[ids] > 0]
    z = minimum[np.ix_(active, active)]
    omissions = n - rk[active, None] - rk[active][None, :] + z
    print(label, "cuts:", (a, b), "choices:", tuple(choices[t] for t in triple),
          "count:", count, "net vs split 12:", count-B,
          "minimum common ones/zeros:", (int(z.min()), int(omissions.min())))
    print("  Nonzero rank deltas:", [(int(k), int(delta[k])) for k in ranks if delta[k]])
    if not feasible:
        h, j = np.argwhere(~ok[np.ix_(active, active)])[0]
        print("  Incompatible layers (k,m,quota):", layers[active[h]], layers[active[j]],
              "attain common ones/zeros:", (int(z[h, j]), int(omissions[h, j])))

describe("First valid maximizer", winners[0])
i14 = choices.index((14, 0))
describe("Fixed split 14", next(row for row in valid if row[4] == (i14,)*3))
if mixed:
    describe("Best valid changing-prefix profile", max(mixed, key=lambda row: row[0]))
below = [row for row in valid if row[0] < best]
if below:
    describe("Best valid strict runner-up", max(below, key=lambda row: row[0]))
describe("Best before compatibility", max(records, key=lambda row: row[0]))
```
