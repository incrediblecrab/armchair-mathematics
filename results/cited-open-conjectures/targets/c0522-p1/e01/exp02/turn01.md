```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

n = 22
F = (1 << n) - 1
levels = range(0, 13, 2)

# Index every even set of size <= 12 by its translation orbit within its level.
orbit = np.full(F + 1, -1, dtype=np.int32)
reps = {k: [] for k in levels}
weights = {k: [] for k in levels}
for s in range(F + 1):
    k = s.bit_count()
    if k > 12 or k % 2 or orbit[s] != -1:
        continue
    idx = len(reps[k])
    reps[k].append(s)
    t, w = s, 0
    while True:
        orbit[t] = idx
        w += 1
        t = ((t << 1) & F) | (t >> 21)
        if t == s:
            break
    weights[k].append(w)

for k in levels:
    assert sum(weights[k]) == comb(n, k)
    reps[k] = np.asarray(reps[k], dtype=np.int32)
    weights[k] = np.asarray(weights[k], dtype=np.int32)
print("Translation orbits by set size:", {k: len(reps[k]) for k in levels})

# p(S) = sum_y p(S - {x,y}), for x the least vertex and xy an edge.
trans = {}
for k in range(2, 13, 2):
    s = reps[k][:, None]
    v = np.nonzero((s >> np.arange(n, dtype=np.int32)) & 1)[1]
    v = v.reshape(-1, k).astype(np.int32)
    x, y = v[:, :1], v[:, 1:]
    diff = y - x
    dist = np.minimum(diff, n - diff).astype(np.uint8)
    sub = orbit[s ^ (1 << x) ^ (1 << y)]
    assert np.all(sub >= 0)
    trans[k] = sub, dist

outside = orbit[F ^ reps[10]]
anchored = np.fromiter((s for s in range(1, F + 1, 2) if s.bit_count() == 10),
                       dtype=np.int32, count=comb(21, 9))
tests = {}
for d in range(1, 12):
    e = 1 | (1 << d)
    s = anchored[(anchored & e) == e]
    assert len(s) == comb(20, 8)
    tests[d] = s, orbit[s], orbit[s ^ e], orbit[F ^ s]

def distance(z):
    z %= n
    return min(z, n - z)

def matching(mask, p, allow):
    result = []
    while mask:
        a = mask & -mask
        x = a.bit_length() - 1
        for y in range(x + 1, n):
            b = 1 << y
            if mask & b and allow[distance(y-x)]:
                t = mask ^ a ^ b
                if p[t.bit_count()][orbit[t]]:
                    result.append((x, y))
                    mask = t
                    break
        else:
            raise AssertionError("positive table entry had no matching")
    return result

rows = []
for r in range(4):
    for pairs in combinations(range(1, 11), r):
        equiv = {tuple(sorted(distance(3**i * d) for d in pairs)) for i in range(5)}
        if pairs != min(equiv):
            continue
        for anti in (0, 1):
            D = pairs + ((11,) if anti else ())
            delta = 21 - 2*r - anti
            allow = np.array([d != 0 and d not in D for d in range(12)], dtype=bool)
            p = {0: np.ones(1, dtype=np.int32)}
            for k in range(2, 13, 2):
                sub, dist = trans[k]
                p[k] = (p[k-2][sub] * allow[dist]).sum(axis=1, dtype=np.int32)
            if not D:
                assert np.all(p[10] == 945) and np.all(p[12] == 10395)

            bad = p[10] == 0
            direct_bad = bad & (p[12][outside] > 0)
            ext = not np.any(direct_bad)
            assert np.any(p[12] > 0) and ext == (not np.any(bad))
            bad_example = None
            if not ext:
                j = int(np.flatnonzero(direct_bad)[0])
                s = int(reps[10][j])
                bad_example = (tuple(i for i in range(n) if s >> i & 1),
                               matching(F ^ s, p, allow))

            witnesses, margins = {}, {}
            for d, (sets, ix, rem, out) in tests.items():
                if not allow[d]:
                    continue
                total, through = p[10][ix], p[8][rem]
                avoiding = total - through
                assert np.all(avoiding >= 0)
                usable = (total > 0) & (p[12][out] > 0)
                margins[d] = int(avoiding[usable].min())
                hits = np.flatnonzero(usable & (avoiding == 0))
                if len(hits):
                    j = int(hits[0])
                    s = int(sets[j])
                    witnesses[d] = (tuple(i for i in range(n) if s >> i & 1),
                                    int(total[j]), int(through[j]), int(p[12][out[j]]),
                                    matching(F ^ s, p, allow))
            rows.append(dict(D=D, mult=len(equiv), delta=delta, ext=ext,
                             badsets=int(weights[10][bad].sum()),
                             bad_example=bad_example, min10=int(p[10].min()),
                             min12=int(p[12].min()), witnesses=witnesses,
                             margins=margins, missing=len(margins)-len(witnesses)))

assert len(rows) == 72 and sum(z["mult"] for z in rows) == 352
print("Coverage histogram: degree, extendable?, witnessed distances, present distances"
      " -> (representatives, original lists)")
hist = {}
for z in rows:
    key = z["delta"], bool(z["ext"]), len(z["witnesses"]), len(z["margins"])
    a, b = hist.get(key, (0, 0))
    hist[key] = a + 1, b + z["mult"]
for key in sorted(hist):
    print(key, hist[key])

good = [z for z in rows if z["ext"]]
full = [z for z in good if not z["missing"]]
best = min(z["missing"] for z in good)
nearest = [z for z in good if z["missing"] == best]
print("Extendable / minimal (representatives, original lists):",
      (len(good), sum(z["mult"] for z in good)), (len(full), sum(z["mult"] for z in full)))
print("Fewest unwitnessed distances:", best, "attained by:", [z["D"] for z in nearest])
for z in (full if full else nearest[:3]):
    print("Complement distances:", z["D"], "delta:", z["delta"],
          "min p10, p12:", z["min10"], z["min12"])
    print("Minimum avoiding count by distance (matchable S and outside):", z["margins"])
    for d, cert in z["witnesses"].items():
        print("d, (S, p(S), p(S-{0,d}), p(outside), outside matching):", d, cert)
fail = [z for z in rows if not z["ext"]]
if fail:
    z = fail[0]
    print("Example nonextendable: complement distances, number of bad 10-sets, "
          "(bad S, outside matching):", z["D"], z["badsets"], z["bad_example"])
```
