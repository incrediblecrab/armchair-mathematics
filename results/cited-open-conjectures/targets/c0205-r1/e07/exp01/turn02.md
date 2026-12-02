```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic

# Independent replay: no SAT, no orbit reduction on T. Test joint cut
# feasibility by integral bipartite flow, using all 128 Hall inequalities.
start = monotonic()
I = range(7)
V = (1 << 14) - 1
def bit(i, j):
    return 1 << (7*i + j)

diag = sum(bit(i, i) for i in I)
full = ((1 << 49) - 1) ^ diag
rect = [[sum(w << (7*i) for i in I if u >> i & 1)
         for w in range(128)] for u in range(128)]

cuts = []
total = 0
for a, b in combinations(range(14), 2):
    live = V ^ (1 << a) ^ (1 << b)
    l = (live - 1) & live
    while l:
        r = live ^ l
        xl, yl, xr, yr = l & 127, l >> 7, r & 127, r >> 7
        allow = full & ~(rect[xl][xr] | rect[yr][yl])
        sizes = [((allow >> (7*i)) & 127).bit_count() for i in I]
        if min(sizes) >= 2:
            tight = sum(1 << i for i in I if sizes[i] == 2)
            cuts.append((allow, tight, rect[xl][yr], rect[yl][xr]))
        total += 1
        l = (l - 1) & live
assert total == 372554

# Lane J holds min(row demand, number of available entries in columns J).
# Each lane is one byte; all subsequent additions stay below 256 per lane.
def pack(vals):
    return int.from_bytes(bytes(vals), "little")
high = pack([128]*128)
contrib = {k: [pack(min(k, (a & j).bit_count()) for j in range(128))
               for a in range(128)] for k in (2, 3)}

jobs = [
    ("P4+P3", [(0,1),(1,2),(2,3),(4,5),(5,6)]),
    ("K1,3+P3", [(0,1),(0,2),(0,3),(4,5),(5,6)]),
    ("P5+P2", [(0,1),(0,3),(1,2),(3,4),(5,6)]),
    ("fork5+P2", [(0,1),(0,3),(0,4),(1,2),(5,6)]),
    ("star5+P2", [(0,1),(0,2),(0,3),(0,4),(5,6)]),
    ("P6+K1", [(0,1),(0,4),(1,2),(2,3),(4,5)]),
    ("arms311+K1", [(0,1),(0,4),(1,2),(1,3),(4,5)]),
    ("double-star+K1", [(0,1),(0,4),(0,5),(1,2),(1,3)]),
    ("arms221+K1", [(0,1),(0,3),(0,5),(1,2),(3,4)]),
    ("broom6+K1", [(0,1),(0,3),(0,4),(0,5),(1,2)]),
    ("star6+K1", [(0,1),(0,2),(0,3),(0,4),(0,5)]),
]
audit = sha256()
global_min, global_max = Counter(), Counter()
weighted = 0

def test_shape(name, edges):
    q = sum(bit(i,j) | bit(j,i) for i,j in edges)
    degree = [sum(i in e for e in edges) for i in I]
    cols = [4-d for d in degree]
    aut = sum(all(q & bit(p[i],p[j]) for i,j in edges)
              for p in permutations(I))
    multiplicity = 5040 // aut
    dest = {bit(i,j): k for k,(i,j) in enumerate(edges)}
    pools = [set() for _ in edges]
    for allow, tight, trect, qrect in cuts:
        k = dest.get(qrect & q)
        if k is not None:
            pools[k].add((allow, tight, trect))
    mins, maxs = Counter(), Counter()
    for tri in combinations(I, 3):
        support = sum(1 << i for i in tri)
        rows = [3 - (support >> i & 1) for i in I]
        assert sum(rows) == sum(cols) == 18
        tables = [contrib[k] for k in rows]
        bias = pack(128 - sum(cols[j] for j in I if subset >> j & 1)
                    for subset in range(128))

        @lru_cache(None)
        def hall(allow):
            if min(cols) < 0:
                return False
            lanes = bias
            for table in tables:
                lanes += table[allow & 127]
                allow >>= 7
            return lanes & high == high

        for fixed in (None, *tri):
            if fixed is None:
                t = sum(bit(i,i) for i in tri)
            else:
                j,k = (j for j in tri if j != fixed)
                t = bit(fixed,fixed) | bit(j,k) | bit(k,j)
            options = []
            for pool in pools:
                masks = {a for a, tight, cross in pool
                         if not (tight & ~support or cross & t) and hall(a)}
                # More allowed entries can serve every completion of a subset.
                maximal = []
                for a in sorted(masks, key=lambda a: (-a.bit_count(), a)):
                    if not any(a & m == a for m in maximal):
                        maximal.append(a)
                options.append(maximal)
            order = sorted(range(5), key=lambda k: len(options[k]))

            @lru_cache(None)
            def possible(want, allow):
                if not hall(allow):
                    return False
                if not want:
                    return True
                k = next(k for k in order if want >> k & 1)
                return any(possible(want ^ (1 << k), allow & a)
                           for a in options[k])

            feasible = [possible(w, full) for w in range(32)]
            assert not feasible[31], (name, tri, fixed)
            # -1 means no degree completion even without a witness requirement.
            most = max((w.bit_count() for w in range(32) if feasible[w]), default=-1)
            obstruction = min(w.bit_count() for w in range(32) if not feasible[w])
            mins[obstruction] += 1
            maxs[most] += 1
            audit.update(bytes(feasible))
            possible.cache_clear()
        hall.cache_clear()
    assert sum(mins.values()) == sum(maxs.values()) == 140
    global_min.update(mins)
    global_max.update(maxs)
    print(name, "labelled_forests", multiplicity,
          "smallest_impossible_subset", dict(sorted(mins.items())),
          "maximum_simultaneous_pairs_before_connectivity", dict(sorted(maxs.items())),
          "seconds", round(monotonic()-start, 1), flush=True)
    return 140*multiplicity

for name, edges in jobs:
    weighted += test_shape(name, edges)
assert weighted == 1872780 and sum(global_min.values()) == 1540
print("TOTAL", "labelled_(Q,T)", weighted,
      "min_hist_over_1540", dict(sorted(global_min.items())),
      "max_hist_over_1540", dict(sorted(global_max.items())),
      "feasibility_truth_tables_SHA256", audit.hexdigest(), flush=True)
```
