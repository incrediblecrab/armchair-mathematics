```python
import hashlib
import math
import random
import time
from collections import Counter

import numpy as np

start = time.monotonic()

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def independent(cols, mask):
    piv = {}
    for i in positions(mask):
        v = cols[i]
        while v:
            j = v.bit_length() - 1
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
        else:
            return False
    return True

# The remaining n=24 mask has one full residue class mod 3 and
# one point in each other class. Use the code u[3*j+r] = f(j) XOR g(r).
n, D = 24, 2397773
a, b = 8, 3
fibres = [[i for i in positions(D) if i % b == r] for r in range(b)]
assert sorted(map(len, fibres)) == [1, 1, 8]
cols = [(1 << (a - 1 + r)) | ((1 << (j - 1)) if j else 0)
        for j in range(a) for r in range(b)]
d = D.bit_count()
assert all(independent(cols, rot(D, t, n)) for t in range(n))
C = [0]
for j in range(d):
    row = sum(((v >> j) & 1) << i for i, v in enumerate(cols))
    C += [u ^ row for u in C]
assert len(set(C)) == 1 << d and {rot(u, b, n) for u in C} == set(C)
z = Counter(rot(u, t, n) for t in range(b) for u in C)
assert z[0] == b and all(z[rot(u, 1, n)] == v for u, v in z.items())
for t in range(n):
    E = rot(D, t, n)
    bins = Counter()
    for u, v in z.items():
        bins[u & E] += v
    assert len(bins) == 1 << d and set(bins.values()) == {b}
print("closed n=24 exception: D positions, fibres, columns, denominator,"
      " positive-vector numerator histogram, bins per translate:",
      list(positions(D)), fibres, cols, b, dict(sorted(Counter(z.values()).items())),
      len(bins), flush=True)

def classes(n):
    # Enumerate binary necklaces, accumulating the exact number of labeled
    # sets represented by each affine/complement class.
    a = [0] * (n + 1)
    def necklaces(t, p, x):
        if t > n:
            if n % p == 0:
                yield x, p
            return
        c = a[t-p]
        a[t] = c
        yield from necklaces(t+1, p, 2*x+c)
        if c == 0:
            a[t] = 1
            yield from necklaces(t+1, t, 2*x+1)
    arr = np.fromiter(necklaces(1, 1, 0), dtype=[("x", "<u4"), ("p", "u1")])
    r = arr["x"].copy()
    best = r.copy()
    U = (1 << n) - 1
    for m in range(1, n):
        if math.gcd(m, n) != 1:
            continue
        v = np.zeros_like(r)
        for i in range(n):
            v |= ((r >> i) & 1) << ((m*i) % n)
        for _ in range(n):
            np.minimum(best, v, out=best)
            np.minimum(best, U ^ v, out=best)
            v = ((v << 1) & U) | (v >> (n-1))
    keys, inv = np.unique(best, return_inverse=True)
    mass = np.zeros(len(keys), dtype=np.int64)
    np.add.at(mass, inv.ravel(), arr["p"])
    assert int(mass.sum()) == 1 << n and keys[0] == 0 and mass[0] == 2
    return keys[1:], mass[1:]

def build(n, D, limit=400):
    U = (1 << n) - 1
    E = D if 2*D.bit_count() <= n else U ^ D
    k = E.bit_count()
    roots = list(positions(E))
    free = list(positions(U ^ E))
    masks = [rot(E, t, n) for t in range(n)]
    inc = [[t for t, m in enumerate(masks) if (m >> i) & 1] for i in range(n)]
    M = (1 << (1 << k)) - 1
    low = [M // ((1 << (1 << j)) + 1) for j in range(k)]
    init, cols0 = [1]*n, [0]*n
    for j, i in enumerate(roots):
        v = cols0[i] = 1 << j
        for t in inc[i]:
            init[t] |= init[t] << v
    rng = random.Random((n << n) + D)
    order = free.copy()
    for trial in range(1, limit + 1):
        spans, cols = init.copy(), cols0.copy()
        rng.shuffle(order)
        for i in order:
            forbidden = 0
            for t in inc[i]:
                forbidden |= spans[t]
            allowed = M ^ forbidden
            if not allowed:
                break
            target, v = rng.randrange(allowed.bit_count()), 0
            for j in reversed(range(k)):
                h = 1 << j
                left = allowed & ((1 << h) - 1)
                c = left.bit_count()
                if target < c:
                    allowed = left
                else:
                    target -= c
                    allowed >>= h
                    v += h
            cols[i] = v
            flips = [(1 << j, low[j]) for j in positions(v)]
            for t in inc[i]:
                s = spans[t]
                for h, l in flips:
                    s = ((s & l) << h) | ((s >> h) & l)
                spans[t] |= s
        else:
            assert all(independent(cols, m) for m in masks)
            dual = [0]*n
            for j, i in enumerate(free):
                dual[i] = 1 << j
            for j, i in enumerate(roots):
                dual[i] = sum(((cols[f] >> j) & 1) << l for l, f in enumerate(free))
            assert all(independent(dual, U ^ m) for m in masks)
            return trial, E, cols
    return None

for n in (25, 26):
    keys, masses = classes(n)
    print("n, total nontrivial affine/complement classes:", n, len(keys), flush=True)
    digest, failed, covered, hardest = hashlib.sha256(), [], 2, (0,)
    for j, (key, mass) in enumerate(zip(keys, masses), 1):
        D = int(key)
        result = build(n, D)
        if result is None:
            failed.append((D, int(mass)))
        else:
            trial, E, cols = result
            covered += int(mass)
            digest.update(repr((n, D, E, cols)).encode("ascii") + b"\n")
            if trial > hardest[0]:
                hardest = (trial, D, E, cols)
        if time.monotonic() - start > 240:
            break
    print("n, processed/total, last D, labeled sets certified including trivial,"
          " unresolved (mask,mass), hardest (trial,D,E,columns), witness digest, seconds:",
          n, (j, len(keys)), D, covered, failed, hardest, digest.hexdigest(),
          round(time.monotonic() - start, 1), flush=True)
    if time.monotonic() - start > 240:
        break
```
