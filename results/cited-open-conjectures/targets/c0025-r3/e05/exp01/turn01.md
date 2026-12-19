```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm, prod
import numpy as np

# Adjacent coordinates are hyperbolic pairs. Encode a + omega*b as a | (b << 6).
def J(x):
    return ((x & 21) << 1) | ((x & 42) >> 1)

B = [[(J(x) & y).bit_count() % 2 for y in range(64)] for x in range(64)]
omega = [(x >> 6) | (((x & 63) ^ (x >> 6)) << 6) for x in range(4096)]

# Choose binary transvections whose conjugates include every transvection.
dirs = [1, 2, 4, 8, 16, 32, 5, 20]
while True:
    reach = set(dirs)
    queue = list(dirs)
    for x in queue:
        for v in dirs:
            y = x ^ v if B[x][v] else x
            if y not in reach:
                reach.add(y)
                queue.append(y)
    if len(reach) == 63:
        break
    dirs.append(min(set(range(1, 64)) - reach))

gens = []
for v in dirs:
    t = [x ^ v if B[x][v] else x for x in range(64)]
    gens.append([t[x & 63] | (t[x >> 6] << 6) for x in range(4096)])
# A determinant-one unitary diagonal: omega,omega,omega^2,omega^2,1,1.
mask = lambda z: z | (z << 6)
gens.append([(omega[x] & mask(3)) | (omega[omega[x]] & mask(12)) |
             (x & mask(48)) for x in range(4096)])

def rref(rows):
    p = [0] * 12
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if not p[i]:
                p[i] = x
                break
            x ^= p[i]
    for i, x in enumerate(p):
        if x:
            for j in range(i + 1, 12):
                if p[j] & (1 << i):
                    p[j] ^= x
    return tuple(x for x in p if x)

def triple(rows):
    a = tuple(rows)
    b = tuple(omega[x] for x in a)
    return min(rref(a), rref(b), rref(omega[x] for x in b))

W = triple(1 << j for j in range(6))
orbit = [W]
seen = {W}
for E in orbit:
    for t in gens:
        F = triple(t[x] for x in E)
        if F not in seen:
            seen.add(F)
            orbit.append(F)

Gsize = 2**15 * prod(2**i - (-1)**i for i in range(2, 7)) // 3
Hsize = 2**9 * prod(2**(2*i) - 1 for i in range(1, 4))
n = len(orbit)
print("distinct triples, group order, stabilizer order:", n, Gsize, Hsize, flush=True)
assert n == 6336 and n * Hsize == Gsize

# For each triple, label its three disjoint sets of nonzero vectors 1,2,3.
rows = np.array(orbit, dtype=np.uint16)
ids = np.arange(n)[:, None]
span = np.zeros((n, 64), dtype=np.uint16)
for i in range(6):
    k = 1 << i
    span[:, k:2*k] = span[:, :k] ^ rows[:, i:i+1]
label = np.zeros((n, 4096), dtype=np.uint8)
om = np.array(omega, dtype=np.uint16)
for k in (1, 2, 3):
    assert not label[ids, span[:, 1:]].any()
    label[ids, span[:, 1:]] = k
    span = om[span]

# Enumerate Sp_6(2) exactly as ordered symplectic bases; pack columns in 6-bit slots.
@lru_cache(None)
def bases(U):
    if len(U) == 1:
        return np.zeros(1, dtype=np.uint64)
    parts = []
    for u in U[1:]:
        for v in U:
            if B[u][v]:
                perp = tuple(w for w in U if not (B[u][w] or B[v][w]))
                parts.append((bases(perp) << 12) | (u | (v << 6)))
    return np.concatenate(parts)

H = np.sort(bases(tuple(range(64))))
bases.cache_clear()
assert len(H) == Hsize and np.all(H[1:] > H[:-1])
lanes = sum(1 << (6*i) for i in range(6))

def conjugate(A, v):
    # Right multiplication by t_v adds (Av)(Jv)^T; then apply t_v on the left.
    Av = np.zeros_like(A)
    jv = J(v)
    for i in range(6):
        if v & (1 << i):
            Av ^= (A >> (6*i)) & 63
    T = A ^ (Av * sum(1 << (6*i) for i in range(6) if jv & (1 << i)))
    flags = np.zeros_like(T)
    for i in range(6):
        if jv & (1 << i):
            flags ^= T >> i
    return T ^ ((flags & lanes) * v)

def inspect(h):
    cols = [(h >> (6*i)) & 63 for i in range(6)]
    t = [0] * 64
    for x in range(1, 64):
        bit = x & -x
        t[x] = t[x ^ bit] ^ cols[bit.bit_length() - 1]
    unvisited = set(range(64))
    order = 1
    while unvisited:
        x = next(iter(unvisited))
        length = 0
        while x in unvisited:
            unvisited.remove(x)
            x = t[x]
            length += 1
        order = lcm(order, length)
    t = np.array(t, dtype=np.uint16)
    image = t[rows & 63] | (t[rows >> 6] << 6)
    labels = label[ids, image]
    same = np.all(labels == labels[:, :1], axis=1)
    first = labels[:, 0]
    individual = int(np.count_nonzero(same & (first == 1)))
    cycled = int(np.count_nonzero(same & (first > 1)))
    return order, individual + cycled, cycled

visited = np.zeros(Hsize, dtype=bool)
table = []
i = 0
while i < Hsize:
    if visited[i]:
        i += 1
        continue
    h = int(H[i])
    visited[i] = True
    front = H[i:i+1]
    size = 1
    while front.size:
        nbr = np.unique(np.concatenate([conjugate(front, v) for v in dirs]))
        idx = np.searchsorted(H, nbr)
        assert np.array_equal(H[idx], nbr)
        idx = idx[~visited[idx]]
        visited[idx] = True
        size += len(idx)
        front = H[idx]
    order, f, cycled = inspect(h)
    assert f > 0 and Hsize % size == 0
    table.append((order, h, size, f, cycled))
    i += 1

assert sum(r[2] for r in table) == Hsize
assert [(s, f, c) for o, h, s, f, c in table if o == 1] == [(1, 6336, 0)]
print("order packed_representative H_class_size fixed_triples fixed_by_cycling")
for r in sorted(table):
    print(*r)

hist = Counter()
for order, h, size, f, cycled in table:
    hist[f] += size
delta = 1 - sum(Fraction(m, Hsize * f) for f, m in hist.items())
assert (delta * Gsize).denominator == 1
print("fixed triples -> number of stabilizer elements:", sorted(hist.items()))
print("derangements:", delta * Gsize, "out of", Gsize)
print("delta:", delta, "gap above 89/325:", delta - Fraction(89, 325))
```
