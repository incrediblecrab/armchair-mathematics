```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import lcm, prod
import numpy as np

types = list(combinations(range(6), 2)) + [(i, i) for i in range(6)]
tid = {pair: t for t, pair in enumerate(types)}

def search(w):
    m = sum(w) // 2
    k = m // 2
    cross = ((np.arange(1 << 15)[:, None] >> np.arange(15)) & 1).astype(np.uint8)
    inside = ((np.arange(64)[:, None] >> np.arange(6)) & 1).astype(np.uint8)
    dx = np.zeros((1 << 15, 6), dtype=np.uint8)
    for t, (i, j) in enumerate(types[:15]):
        dx[:, i] += w[j] * cross[:, t]
        dx[:, j] += w[i] * cross[:, t]
    deg = dx[None, :, :] + (inside * (np.array(w, dtype=np.uint8) - 1))[:, None, :]
    lo, hi = deg.min(axis=2), deg.max(axis=2)
    ids = np.flatnonzero((lo >= m + 2) & (hi > lo)).astype(np.int32)
    del deg, hi
    # This degree bound also guarantees connectivity, even after one deletion.
    labeled = len(ids)
    i, j = next((i, j) for i, j in types[:15] if w[i] == w[j])
    perm = list(range(6))
    perm[i], perm[j] = perm[j], perm[i]
    swap = np.zeros_like(ids)
    for t, (i, j) in enumerate(types):
        u = tid[tuple(sorted((perm[i], perm[j])))]
        swap |= ((ids >> t) & 1) << u
    ids = ids[ids <= swap]
    print("PROFILE", w, "k", k, "labeled qualifying", labeled,
          "size-preserving template orbits", len(ids), flush=True)

    states = [a for a in product(*(range(v + 1) for v in w))
              if sum(a) <= m and sum(a) % 2 == 0]
    index = {a: r for r, a in enumerate(states)}
    def sub(a, i, j):
        b = list(a)
        b[i] -= 1
        b[j] -= 1
        return index[tuple(b)]
    transitions = []
    for a in states[1:]:
        i = next(i for i, v in enumerate(a) if v)
        transitions.append([(sub(a, i, j), tid[i, j], a[j] - (j == i))
                            for j in range(i, 6) if a[j] > (j == i)])
    half = [a for a in states if sum(a) == m]
    h = np.array([index[a] for a in half])
    hc = np.array([index[tuple(x-y for x, y in zip(w, a))] for a in half])
    probes = []
    for i, j in types:
        # A second twin can be transposed with an endpoint to avoid a fixed edge.
        s = np.array([v for v, a in enumerate(half)
                      if (a[i] == 2 if i == j else a[i] == a[j] == 1)], dtype=int)
        b = np.array([sub(half[v], i, j) for v in s], dtype=int)
        probes.append((s, b))

    # Every partial sum is bounded by the matching count in K_m.
    dtype = np.uint16 if m == 12 else np.uint32
    assert prod(range(1, m, 2)) <= np.iinfo(dtype).max
    ext = np.zeros(len(ids), dtype=bool)
    unmatchable = np.zeros(len(ids), dtype=np.int32)
    coverage = np.zeros(len(ids), dtype=np.int32)
    for start in range(0, len(ids), 1024):
        sl = slice(start, min(start + 1024, len(ids)))
        g = ids[sl]
        present = ((g[None, :] >> np.arange(21)[:, None]) & 1).astype(dtype)
        weight = present[:, None, :] * np.arange(max(w)+1, dtype=dtype)[None, :, None]
        d = np.empty((len(states), len(g)), dtype=dtype)
        d[0] = 1
        tmp = np.empty(len(g), dtype=dtype)
        for r, tr in enumerate(transitions, 1):
            b, t, c = tr[0]
            np.multiply(d[b], weight[t, c], out=d[r])
            for b, t, c in tr[1:]:
                np.multiply(d[b], weight[t, c], out=tmp)
                np.add(d[r], tmp, out=d[r])
        H, C = d[h], d[hc]
        good = ((H > 0) == (C > 0)).all(axis=0)
        ext[sl] = good
        unmatchable[sl] = (H == 0).sum(axis=0)
        masks = np.zeros(len(g), dtype=np.int32)
        for t, (s, b) in enumerate(probes):
            # For a present fixed edge, d[b] counts exactly the matchings using it.
            hit = ((H[s] == d[b]) & (H[s] > 0) & (C[s] > 0)).any(axis=0)
            masks |= (hit & (present[t] != 0)).astype(np.int32) << t
        coverage[sl] = masks
        del d, H, C

    wins = ext & (coverage == ids)
    print("half occupancies", len(half), "extendable", int(ext.sum()),
          "extendable with paired unmatchable occupancies", int((ext & (unmatchable > 0)).sum()),
          "extendable with zero witnessed types", int((ext & (coverage == 0)).sum()),
          "minimally extendable", int(wins.sum()), flush=True)
    by_missing = Counter()
    best = None
    scale = lcm(*range(1, 22))
    for z in np.flatnonzero(ext):
        g, mask = int(ids[z]), int(coverage[z])
        n, f = g.bit_count(), mask.bit_count()
        by_missing[n-f] += 1
        key = (f * (scale // n), f, -g)
        if best is None or key > best[0]:
            best = (key, z)
    print("number of unwitnessed types -> extendable templates", sorted(by_missing.items()))
    print("type (0-based): [extendable templates containing it, those with a witness]",
          [(p, int(np.count_nonzero(ext & (((ids >> t) & 1) != 0))),
               int(np.count_nonzero(ext & (((coverage >> t) & 1) != 0))))
           for t, p in enumerate(types)], flush=True)
    if best is None:
        return
    z = best[1]
    g = int(ids[z])
    active = [p for t, p in enumerate(types) if (g >> t) & 1]
    degrees = [sum(w[j] - (i == j) for j in range(6)
                   if tuple(sorted((i, j))) in active) for i in range(6)]
    print("highest witnessed fraction: mask", g, "present types", active,
          "cell degrees", degrees, "unmatchable half occupancies", int(unmatchable[z]))

    # Independently recompute this representative with scalar Python integers.
    @lru_cache(None)
    def P(a):
        if not any(a):
            return 1
        i = next(i for i, x in enumerate(a) if x)
        total = 0
        for j in range(i, 6):
            choices = a[j] - (i == j)
            if choices > 0 and (i, j) in active:
                b = list(a)
                b[i] -= 1
                b[j] -= 1
                total += choices * P(tuple(b))
        return total
    def complement(a):
        return tuple(v-x for v, x in zip(w, a))
    assert all(bool(P(a)) == bool(P(complement(a))) for a in half)
    witness = {}
    for t, (i, j) in enumerate(types):
        if (i, j) not in active:
            continue
        s, bs = probes[t]
        for v, b in zip(s, bs):
            a = half[v]
            p, q, c = P(a), P(states[b]), P(complement(a))
            if p == q and p and c:
                witness[(i, j)] = (a, p, q, c)
                break
    assert sum(1 << tid[e] for e in witness) == int(coverage[z])
    print("witnesses: type -> (residual occupancy, P(residual), P(residual minus endpoints), P(complement))",
          witness, flush=True)

for profile in [(2, 3, 4, 4, 5, 6), (3, 3, 4, 5, 6, 7)]:
    search(profile)
```
