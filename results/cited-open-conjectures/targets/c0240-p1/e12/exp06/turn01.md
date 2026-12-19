```python
from collections import Counter
from itertools import combinations
import numpy as np

# Bit z denotes (z mod 7, z mod 3); translation by z is cyclic rotation.
N = 21
FULL = (1 << N) - 1
L = (0, 1, 3)

def bit(x, y):
    return 1 << ((15*x + 7*y) % N)

def rot(a, t):
    return ((a << t) & FULL) | (a >> (N-t))

def rows(a):
    return tuple(sum(1 << x for x in range(7) if a & bit(x, y))
                 for y in range(3))

def witnesses(E):
    ws = []
    for i in range(7):
        others = [(i-j) % 7 for j in L if j]
        common = sum(bit(x, y) for x in others
                     for y in range(1 + (x in E)))
        ws.extend(common | bit(i, y) for y in range(1 + (i in E)))
    assert all(a & b for a in ws for b in ws)
    return ws

def ie_coefficients(ws):
    c = Counter()
    for w in ws:
        delta = Counter({w: 1})
        for u, k in c.items():
            delta[u | w] -= k
        c.update(delta)
        c = Counter({u: k for u, k in c.items() if k})
    return c

pc = np.zeros(1 << N, dtype=np.uint8)
for i in range(N):
    pc[1 << i:2 << i] = 1 + pc[:1 << i]
a = np.arange(1 << N, dtype=np.uint32)
a = a[(pc[a] >= 11) & (pc[a] <= 17)]
for t in range(1, N):
    a = a[a <= rot(a, t)]
blocks = {d: a[pc[a] == d] for d in range(11, 18)}
print("d=11..17, D counts modulo translation:", [len(v) for v in blocks.values()])

def literal(D, ws):
    holes = set()
    for w in ws:
        g = FULL
        for t in range(N):
            if (w >> t) & 1:
                g &= rot(D, t)
        h = g
        while True:
            holes.add(h)
            if not h:
                break
            h = (h-1) & g
    return len(holes)

# Translating every shift mask by the same element translates all generated
# holes. Thus 0, 1, or 2 doubled sites have exactly these rotation types.
profiles = [(), (0,), (0, 1), (0, 2), (0, 3)]
assert all(any({(x+t) % 7 for x in E} == set(C)
               for E in profiles for t in range(7))
           for k in range(3) for C in combinations(range(7), k))

for E in profiles:
    ws = witnesses(E)
    coeff = ie_coefficients(ws)
    print("doubled", E, "generators", len(ws), "nonzero IE terms", len(coeff))
    print("d  maximum  ties_with_star  above_star  best_strictly_below  maximizing_D_rows")
    for d, ds in blocks.items():
        shifts = [rot(ds, t) for t in range(N)]
        cache = {0: np.full_like(ds, FULL)}
        def common(u):
            if u not in cache:
                b = u & -u
                cache[u] = common(u ^ b) & shifts[b.bit_length()-1]
            return cache[u]
        size = np.zeros(len(ds), dtype=np.int64)
        for u, k in coeff.items():
            size += k * (np.int64(1) << pc[common(u)].astype(np.int64))
        maximum = int(size.max())
        D = int(ds[size.argmax()])
        assert literal(D, ws) == maximum
        star = 1 << d
        below = size[size < star]
        print(d, maximum, int((size == star).sum()), int((size > star).sum()),
              int(below.max()) if len(below) else None, rows(D), flush=True)
```
