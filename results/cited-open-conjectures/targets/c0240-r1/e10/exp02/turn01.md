```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd
from heapq import heapify, heappop, heappush
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = monotonic()
n = 25
ALL = (1 << n) - 1
Ks = (4, 6, 8)

def mask(xs):
    return sum(1 << x for x in xs)

def points(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def rot(m, s):
    s %= n
    return ((m << s) & ALL) | (m >> (n - s))

def anchor(m):
    return m >> ((m & -m).bit_length() - 1)

# D is normalized to start with its unique run of length four.
shapes = {}
raw_shapes = 0
for tail in permutations((3, 2, 1)):
    for a, b, c in combinations(range(1, 15), 3):
        gaps = (a, b-a, c-b, 15-c)
        p = d = 0
        for length, gap in zip((4,) + tail, gaps):
            d |= ((1 << length) - 1) << p
            p += length + gap
        assert p == n
        raw_shapes += 1
        keys = []
        for u in range(1, n):
            if gcd(u, n) == 1:
                z = mask((u*x) % n for x in points(d))
                keys.append(min(rot(z, -x) for x in points(z)))
        shapes.setdefault(min(keys), d)
Ds = list(shapes.values())

# Translation orbits of distinguished shift sets and their deletion matrices.
R, index, stabilizer, delete = {}, {}, {}, {}
for j in range(2, 9):
    reps, idx, stab = [], {}, []
    for tail in combinations(range(1, n), j-1):
        m = 1 | mask(tail)
        if m in idx:
            continue
        i = len(reps)
        reps.append(m)
        anchored = {rot(m, -x) for x in points(m)}
        stab.append(j // len(anchored))
        for t in anchored:
            idx[t] = i
    R[j], index[j] = reps, idx
    stabilizer[j] = np.asarray(stab, np.int32)
    assert sum(n // s for s in stab) == comb(n, j)
    if j > 2:
        cols = np.fromiter((index[j-1][anchor(m ^ (1 << x))]
                            for m in reps for x in points(m)),
                           np.int32, count=j*len(reps))
        rows = np.repeat(np.arange(len(reps), dtype=np.int32), j)
        delete[j] = csr_matrix((np.ones(len(cols), np.int32), (rows, cols)),
                               shape=(len(reps), len(R[j-1])))

# Screen every choice by its EXACT number E of eligible, distinct omissions.
# For nonempty omissions supported by all shifts in J, the count is
# 2^|intersection_{h in J}(D+h)| - 1. Binomial inversion gives E.
E = {k: np.empty((len(Ds), len(R[k])), np.int16) for k in Ks}
for lo in range(0, len(Ds), 16):
    batch = Ds[lo:lo+16]
    power = {}
    for j in range(2, 9):
        counts = np.zeros((len(R[j]), len(batch)), np.int32)
        for col, d in enumerate(batch):
            neg = [(-x) % n for x in points(d)]
            ids = [index[j][anchor(mask(t))] for t in combinations(neg, j)]
            np.add.at(counts[:, col], ids, 1)
        counts *= stabilizer[j][:, None]
        power[j] = (1 << counts) - 1
    for k in Ks:
        r = k // 2
        scale = factorial(k-r)
        v = power[r].copy()
        for j in range(r+1, k+1):
            coef = (-1)**(j-r) * comb(j-1, r-1) * (scale // factorial(k-j))
            v = delete[j] @ v + coef * power[j]
        assert np.all(v % scale == 0)
        e = 1 + v // scale
        assert e.min() >= 1 and e.max() <= 2048
        E[k][lo:lo+len(batch)] = e.T

print("normalized D, affine D representatives:", raw_shapes, len(Ds))
for k in Ks:
    a = E[k]
    print("screen", k, "shift orbits", len(R[k]), "choices", a.size,
          "max eligible", int(a.max()), "eligible >=1025", int((a >= 1025).sum()),
          flush=True)

@lru_cache(maxsize=24)
def weights(d):
    hosts = [rot(d, h) for h in range(n)]
    w = {}
    for h, z in enumerate(hosts):
        x = z
        while True:
            w[x] = w.get(x, 0) | (1 << h)
            if not x:
                break
            x = (x-1) & z
    counts = Counter(w.values())
    assert sum(m.bit_count()*v for m, v in counts.items()) == n * 1024
    return tuple(counts.items())

def optimum(d, h, certificate=False):
    r = h.bit_count() // 2
    groups = defaultdict(list)
    strict = []
    for m, w in weights(d):
        t = m & h
        j = t.bit_count()
        if j == r:
            groups[t].append((m, w))
        elif j > r:
            strict.append((m, w))
    eligible = sum(w for _, w in strict) + sum(w for g in groups.values() for _, w in g)
    kept = strict[:] if certificate else []
    lower = sum(w for _, w in strict)
    cost = 0
    for t in sorted(set(groups) | {h ^ t for t in groups}):
        if t > (h ^ t):
            continue
        left, right = groups[t], groups[h ^ t]
        wl, wr = sum(w for _, w in left), sum(w for _, w in right)
        lower += max(wl, wr)
        if not left or not right:
            if certificate:
                kept.extend(left + right)
            continue
        nl, nr = len(left), len(right)
        sink = 1 + nl + nr
        ii = [0]*nl + list(range(1+nl, sink))
        jj = list(range(1, 1+nl)) + [sink]*nr
        cc = [w for _, w in left + right]
        edges = [(i, j) for i, (x, _) in enumerate(left, 1)
                         for j, (y, _) in enumerate(right, 1+nl) if not x & y]
        if not edges:
            if certificate:
                kept.extend(left + right)
            continue
        if len(edges) == nl*nr:
            cost += min(wl, wr)
            if certificate:
                kept.extend(left if wl >= wr else right)
            continue
        for i, j in edges:
            ii.append(i)
            jj.append(j)
            cc.append(eligible + 1)
        cap = csr_matrix((cc, (ii, jj)), shape=(sink+1, sink+1), dtype=np.int32)
        flow = maximum_flow(cap, 0, sink)
        cost += int(flow.flow_value)
        if certificate:
            residual = cap - flow.flow
            residual.eliminate_zeros()
            reach = set(breadth_first_order(residual, 0, directed=True, return_predecessors=False))
            kept.extend(x for i, x in enumerate(left, 1) if i in reach)
            kept.extend(y for j, y in enumerate(right, 1+nl) if j not in reach)
    if certificate:
        assert sum(w for _, w in kept) == eligible - cost
        assert all(x & y for i, (x, _) in enumerate(kept) for y, _ in kept[i:])
    return eligible - cost, eligible, cost, lower, kept

# Search in decreasing eligible weight. Stop exactly when no unexplored
# choice can improve the incumbent; if time-limited, print a rigorous bound.
for ki, k in enumerate(Ks):
    a = E[k]
    orders = {}
    heap = [(-int(row.max()), i, 0) for i, row in enumerate(a)]
    heapify(heap)
    best = tested = 0
    deadline = monotonic() + max(1, (270 - (monotonic()-start)) / (len(Ks)-ki))
    while heap and -heap[0][0] > best and (not tested or monotonic() < deadline):
        neg, i, p = heappop(heap)
        if i not in orders:
            orders[i] = np.argsort(a[i], kind="stable")[::-1]
        order = orders[i]
        j = int(order[p])
        h, d = R[k][j], Ds[i]
        value, eligible, cost, lower, _ = optimum(d, h)
        assert eligible == -neg
        tested += 1
        if value > best:
            best, witness = value, (d, h)
        if p+1 < len(order):
            heappush(heap, (-int(a[i, order[p+1]]), i, p+1))
        if best >= 1025:
            break
    d, h = witness
    value, eligible, cost, lower, kept = optimum(d, h, True)
    upper = max(best, -heap[0][0] if heap else 0)
    print("matching", k, "best", best, "upper", upper, "choices optimized", tested,
          "D", tuple(points(d)), "H", tuple(points(h)),
          "eligible", eligible, "min cover", cost, "heavier-side count", lower,
          "retained mask classes", len(kept), flush=True)
    if best >= 1025:
        print("WIN: keep exactly omissions whose full 25-shift mask is in",
              sorted(m for m, _ in kept), flush=True)
        break
```
