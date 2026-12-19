```python
from collections import Counter
from functools import cache
from heapq import nsmallest
from itertools import combinations
from math import comb
import numpy as np

s = 9
masks = range(1 << s)
pc = int.bit_count
prefix = [np.array([pc(x & ((1 << k) - 1)) for x in masks], dtype=np.int16)
          for k in range(s + 1)]
H = np.maximum.reduce([v[:, None] + v[None, :] - k for k, v in enumerate(prefix)])
H = [row.tobytes() for row in H.astype(np.uint8)]

def compatible(a, b):
    u, x, c = a
    v, y, d = b
    return H[x][y] >= max(u + v, c + d + pc(x) + pc(y) - s)

def bits(z):
    while z:
        b = z & -z
        yield b.bit_length() - 1
        z ^= b

def L(m, r):
    return sum(comb(m, j) for j in range(r + 1))

def run(p, q):
    n = p + s + q
    products = [2 * L(p + 2*i, i) * L(q + 2*(4-i), 4-i) for i in range(5)]
    M = max(products)
    i = products.index(M)
    def in_product(t):
        u, x, c = t
        return (pc(x & ((1 << (2*i)) - 1)) >= i + u
                and c + pc(x >> (2*i + 1)) <= 4-i)
    def weight(t):
        return comb(p, t[0]) * comb(q, t[2])

    T = [(u, x, c) for u in range(p+1) for x in masks for c in range(q+1)]
    T = [t for t in T if compatible(t, t)]
    P = [t for t in T if in_product(t)]
    anchors = [t for t in P if t[0] + t[2] == 4]
    C = [t for t in P if t not in anchors]
    O = [t for t in T if t[0] + t[2] < 4 and not in_product(t)]
    cw, ow = list(map(weight, C)), list(map(weight, O))
    base = sum(cw)
    assert sum(map(weight, P)) == M and len(anchors) == 2
    assert all(compatible(a, b) for a, b in combinations(C, 2))

    N = [sum(1 << j for j, b in enumerate(C) if not compatible(a, b)) for a in O]
    planes = [sum(1 << j for j, w in enumerate(cw) if (w >> k) & 1)
              for k in range(max(cw).bit_length())]
    def cost(D):
        return sum(pc(D & plane) << k for k, plane in enumerate(planes))

    # Minimize deficit per D, then break ties by lexicographic seed types.
    seeds = {}
    npairs = 0
    for a, b in combinations(range(len(O)), 2):
        if not (N[a] & N[b]) or not compatible(O[a], O[b]):
            continue
        npairs += 1
        D = N[a] | N[b]
        key = (-(ow[a] + ow[b]), a, b)
        if D not in seeds or key < seeds[D]:
            seeds[D] = key

    def rank(D):
        neg, a, b = seeds[D]
        return cost(D) + neg, a, b
    Ds = nsmallest(32, seeds, key=rank)
    assert len(Ds) == 32
    print("\n(n,p,q)", (n,p,q), "products", products, "split", i,
          "anchors", anchors, "C weight", base, "target gain", M+1-base)
    print("C types, outsiders, eligible pairs, distinct D:",
          len(C), len(O), npairs, len(seeds))

    def solve(pool):
        adj = [sum(1 << k for k, b in enumerate(pool)
                   if k != j and compatible(O[a], O[b])) for j, a in enumerate(pool)]
        @cache
        def opt(z):
            if not z:
                return 0, 0
            bit = z & -z
            j = bit.bit_length() - 1
            rest = z ^ bit
            w0, mask0 = opt(rest)
            w1, mask1 = opt(rest & adj[j])
            w1 += ow[pool[j]]
            return (w1, mask1 | bit) if w1 > w0 else (w0, mask0)
        val, sel = opt((1 << len(pool)) - 1)
        opt.cache_clear()
        return val, [pool[k] for k in bits(sel)]

    records = []
    for D in Ds:
        deficit, a, b = rank(D)
        eligible = [t for t in range(len(O)) if not (N[t] & ~D)]
        pool = eligible
        if len(pool) > 22:
            others = sorted((t for t in pool if t not in (a,b)), key=lambda t: (-ow[t], t))
            pool = sorted([a, b] + others[:20])
        val, sel = solve(pool)
        assert val == sum(ow[t] for t in sel) and val >= ow[a] + ow[b]
        assert all(compatible(O[j], O[k]) for j, k in combinations(sel, 2))
        records.append((val-cost(D), deficit, len(eligible), D, val, sel))

    print("seed deficit histogram", sorted(Counter(r[1] for r in records).items()))
    print("full pool size histogram", sorted(Counter(r[2] for r in records).items()))
    print("optimal net gain histogram", sorted(Counter(r[0] for r in records).items()))
    gain, deficit, fullsize, D, val, sel = max(records, key=lambda r: r[0])
    deleted = [C[j] for j in bits(D)]
    selected = [O[j] for j in sel]
    _, a, b = seeds[D]
    print("best seed", [O[a], O[b]], "added/deleted weights", val, cost(D))
    print("selected (u,middle_mask,c), middle point 1 = low bit:", selected)
    print("deleted:", deleted)

    # Independently expand the best trade and check the paper's definitions,
    # including pairs in which the same set occurs twice.
    types = (set(C) - set(deleted)) | set(selected)
    F = [x for x in range(1 << n)
         if (p - pc(x & ((1 << p)-1)), (x >> p) & 511, pc(x >> (p+s))) in types]
    min_inter, max_union = n, 0
    for j, x in enumerate(F):
        for k in range(j+1):
            y = F[k]
            min_inter = min(min_inter, pc(x & y))
            max_union = max(max_union, pc(x | y))
    assert len(F) == base + gain and min_inter >= p and max_union <= n-q
    print("actual cardinality, min intersection, max union, measure denominator:",
          len(F), min_inter, max_union, 1 << n)
    print("winning pools", sum(base + r[0] > M for r in records), "of", len(records))

run(2, 2)
run(2, 3)
```
