```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Close the small-exponent gap in the uniform K6 certificate.
# With the bridge unused, H=10 on one side and H=12 on the other suffice.
# Test exact Tutte inequalities, including odd components, on lower boxes.
E = tuple(combinations(range(6), 2))
P = tuple(tuple(E.index(tuple(sorted((p[i], p[j])))) for i, j in E)
          for p in permutations(range(6)))
bits = np.array([[(s >> i) & 1 for i in range(6)] for s in range(64)],
                dtype=np.int16)
cuts = sorted(((a, b) for a in range(64) for b in range(64) if not a & b),
              key=lambda v: ((v[0] | v[1]).bit_count(), v[0].bit_count()))
A, B = np.array(cuts).T
U = 63 ^ (A | B)
I, J = np.array(E).T
cost = bits[B][:, I]*(1-bits[A][:, J]) + bits[B][:, J]*(1-bits[A][:, I])
vv = []
masks = []
for H in (10, 12):
    v = sorted((h for h in product(range(5), repeat=6) if sum(h) == H),
               key=lambda h: sum(i*i for i in h))
    masks.append(((1 << len(v))-1) << len(vv))
    vv.extend(v)
hs = np.array(vv, dtype=np.int16) @ bits.T
diff = (hs[:, A]-hs[:, B]).copy(order="C")
def bitmap(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
lookup = [bitmap(row >= t) for row in diff.T for t in range(-12, 1)]
offset = 13*np.arange(len(cuts)) + 12

@lru_cache(None)
def component_rows(support):
    adj = [0]*6
    for e, (i, j) in enumerate(E):
        if support >> e & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    components = []
    for u in range(64):
        parts = []
        left = u
        while left:
            reach = todo = left & -left
            while todo:
                x = todo & -todo
                todo ^= x
                extra = adj[x.bit_length()-1] & left & ~reach
                reach |= extra
                todo |= extra
            parts.append(reach)
            left ^= reach
        components.append(parts)
    rows = np.array([i for i, u in enumerate(U) if len(components[u]) >= 2],
                    dtype=int)
    parts = np.array([(components[U[i]]+[0]*6)[:6] for i in rows],
                     dtype=int).reshape(-1, 6)
    return rows, parts

def attained(q, m, want):
    m = np.array(m, dtype=np.int16)
    c = cost @ m
    possible = (masks[0] if want & 1 else 0) | (masks[1] if want & 2 else 0)
    for idx in (offset-np.minimum(12, c//q)).tolist():
        possible &= lookup[idx]
        if not possible:
            return 0
    rows, parts = component_rows(sum(1 << i for i in np.flatnonzero(m).tolist()))
    if len(rows):
        adj = np.zeros((6, 6), dtype=np.int16)
        adj[I, J] = adj[J, I] = m
        crossing = (bits @ adj @ bits.T)[parts, B[rows, None]]
    ans = 0
    for j in (0, 1):
        pool = possible & masks[j]
        if not len(rows):
            ans |= int(bool(pool)) << j
            continue
        while pool:
            take = []
            for _ in range(8):
                if not pool:
                    break
                x = pool & -pool
                pool ^= x
                take.append(x.bit_length()-1)
            lhs = q*diff[np.ix_(take, rows)] + c[rows]
            odd = ((q*hs[take][:, parts]+crossing) & 1).sum(axis=2)
            if (lhs >= odd).all(axis=1).any():
                ans |= 1 << j
                break
    return ans

@lru_cache(None)
def ways(n, r, d):
    if r < 0 or r > n*d:
        return 0
    if n == 0:
        return int(r == 0)
    return sum(ways(n-1, r-j, d) for j in range(min(r, d)+1))

@lru_cache(maxsize=180000)
def move(p, mask):
    out = 0
    while mask:
        x = mask & -mask
        mask ^= x
        out |= 1 << P[p][x.bit_length()-1]
    return out

deadline = time.monotonic() + 235
class Stop(Exception):
    pass

def run(q):
    cap = q-1
    deficit = 15*cap-(11*q-6)
    total = ways(15, deficit, cap)
    count = Counter()
    misses = []
    def walk(fixed, free, r, d, group, mult, want):
        count["nodes"] += 1
        if count["nodes"] % 256 == 0 and time.monotonic() > deadline:
            raise Stop
        n = len(free)
        d = min(d, r)
        m = fixed.copy()
        for i in free:
            m[i] = cap-d
        missing = want & ~attained(q, m, want)
        if not missing:
            count["both"] += mult*ways(n, r, d)
            return
        if r == n*d:
            count["missing"] += mult
            if len(misses) < 3:
                misses.append((m, missing))
            return
        for k in range(min(n, r//d)+1):
            if r-k*d > (n-k)*(d-1):
                continue
            seen = set()
            for choice in combinations(free, k):
                mask = sum(1 << i for i in choice)
                if mask in seen:
                    continue
                if k and len(group) > 1:
                    images = [move(p, mask) for p in group]
                    orb = set(images)
                    seen.update(orb)
                    sub = tuple(p for p, v in zip(group, images) if v == mask)
                    size = len(orb)
                else:
                    sub, size = group, 1
                g = fixed.copy()
                for i in choice:
                    g[i] = cap-d
                rest = tuple(i for i in free if not (mask >> i & 1))
                walk(g, rest, r-k*d, d-1, sub, mult*size, missing)
    try:
        if total:
            walk([0]*15, tuple(range(15)), deficit, cap, tuple(range(720)), 1, 3)
        assert count["both"] + count["missing"] == total
        status = "exhaustive"
    except Stop:
        status = "partial"
    print("q, status, labelled sides, both H=10 and H=12, missing, unchecked,"
          " prefix classes, examples:", q, status, total, count["both"],
          count["missing"], total-count["both"]-count["missing"],
          count["nodes"], misses, flush=True)
    return status

for q in (2, 3, 4, 5, 7, 8, 9):
    if run(q) == "partial":
        break
```
