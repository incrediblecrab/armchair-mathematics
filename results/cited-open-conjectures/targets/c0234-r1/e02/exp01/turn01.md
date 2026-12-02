```python
import numpy as np

K = 22
BATCH = 3**9
# 2 = w, 3 = w+1, w^2 = w+1. Addition is XOR.
M = np.array([[0, 0, 0, 0], [0, 1, 2, 3],
              [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.uint8)

def endpoints(start_left, depth, begin, end):
    ids = np.arange(begin, end, dtype=np.int64)
    v = np.zeros((K + 1, len(ids)), dtype=np.uint8)
    prev = v[0]  # color of the forbidden neighbor across the zero edge
    left = start_left
    for power in reversed(range(depth)):
        inc = (1 + (ids // 3**power) % 3).astype(np.uint8)
        u = np.empty_like(v)
        u[0] = prev ^ inc
        l, r = (v, u) if left else (u, v)
        if left:
            r[1] = 0
        for j in range(2, K + 1):
            product = M[r[0], l[j-2]] if j % 4 in (2, 3) else M[l[0], r[j-2]]
            u[j] = v[j] ^ product
            if j == 2 and not left:
                l[1] = l[2]
        prev, v, left = v[0], u, not left
    assert not left  # both searches end on the right
    key = np.zeros(len(ids), dtype=np.uint64)
    for coord in v:
        key = (key << 2) | coord
    return key, prev

nr, nl = 3**12, 3**13
right = np.empty(nr, dtype=np.uint64)
for b in range(0, nr, BATCH):
    e = min(b + BATCH, nr)
    key, pred = endpoints(False, 12, b, e)
    right[b:e] = (key << 2) | pred
order = np.argsort(right, kind="stable")
s = right[order]
print("R paths, distinct full endpoints:", nr,
      1 + np.count_nonzero((s[:-1] >> 2) != (s[1:] >> 2)))

raw = compatible = 0
witness = None
for b in range(0, nl, BATCH):
    e = min(b + BATCH, nl)
    key, pred = endpoints(True, 13, b, e)
    base = key << 2
    lo = s.searchsorted(base)
    hi = s.searchsorted(base + np.uint64(4))
    same_lo = s.searchsorted(base | pred)
    same_hi = s.searchsorted(base | pred, side="right")
    ways = (same_lo - lo) + (hi - same_hi)
    raw += int((hi - lo).sum())
    compatible += int(ways.sum())
    if witness is None and np.any(ways):
        i = int(np.flatnonzero(ways)[0])
        j = lo[i] if lo[i] < same_lo[i] else same_hi[i]
        witness = b + i, int(order[j])

print("L paths, equal-endpoint pairs, compatible pairs:", nl, raw, compatible)

# Independent scalar replay: multiply polynomials modulo X^2+X+1.
def mul(a, b):
    p = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return p ^ (7 if p & 4 else 0)

def replay(start, depth, path_id):
    path = [(start, (0,) * (K + 1))]
    prev = 0
    for power in reversed(range(depth)):
        side, v = path[-1]
        digit, path_id = divmod(path_id, 3**power)
        u = [0] * (K + 1)
        u[0] = prev ^ (digit + 1)
        if side == "L":
            for j in range(2, K + 1):
                u[j] = v[j] ^ (mul(u[0], v[j-2]) if j % 4 >= 2
                                else mul(v[0], u[j-2]))
            dest = "R"
        else:
            u[1] = u[2] = v[2] ^ mul(v[0], u[0])
            for j in range(3, K + 1):
                u[j] = v[j] ^ (mul(v[0], u[j-2]) if j % 4 >= 2
                                else mul(u[0], v[j-2]))
            dest = "L"
        path.append((dest, tuple(u)))
        prev = v[0]
    return path

if witness is not None:
    a = replay("L", 13, witness[0])
    b = replay("R", 12, witness[1])
    assert a[-1] == b[-1] and a[-2][1][0] != b[-2][1][0]
    cycle = a + b[-2::-1]  # finishes at R-zero; close along the zero edge
    assert len(cycle) == len(set(cycle)) == 26
    checks = 0
    for i, (side, v) in enumerate(cycle):
        other, u = cycle[(i + 1) % 26]
        assert side != other and cycle[i-1] != cycle[(i+1) % 26]
        l, r = (v, u) if side == "L" else (u, v)
        assert l[1] == l[2] and r[1] == 0
        for j in range(2, K + 1):
            rhs = mul(r[0], l[j-2]) if j % 4 >= 2 else mul(l[0], r[j-2])
            assert l[j] ^ r[j] == rhs
            checks += 1
    print("path IDs (L,R):", witness)
    print("L-start colors, including start:", [v[0] for _, v in a])
    print("R-start colors, including start:", [v[0] for _, v in b])
    print("common right endpoint:", a[-1][1])
    print("predecessor colors:", a[-2][1][0], b[-2][1][0])
    print("cyclic colors starting at L-zero:", [v[0] for _, v in cycle])
    print("distinct vertices, verified (1) equalities:", len(set(cycle)), checks)
```
