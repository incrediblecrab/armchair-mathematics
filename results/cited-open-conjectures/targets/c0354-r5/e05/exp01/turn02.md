```python
from collections import Counter
from functools import cache
from heapq import nsmallest
from itertools import combinations
from math import comb
import numpy as np

# Same 32 pools and tie breaks as turn 1. For each compatible nonempty
# selection S, also test the smaller deletion N(S), restoring D \ N(S).
pc = int.bit_count
masks = range(512)
prefix = [np.array([pc(x & ((1 << k) - 1)) for x in masks], dtype=np.int16)
          for k in range(10)]
H = np.maximum.reduce([v[:, None] + v[None, :] - k for k, v in enumerate(prefix)])
H = [row.tobytes() for row in H.astype(np.uint8)]

def ok(a, b):
    u, x, c = a
    v, y, d = b
    return H[x][y] >= max(u + v, c + d + pc(x) + pc(y) - 9)

def bits(z):
    while z:
        bit = z & -z
        yield bit.bit_length() - 1
        z ^= bit

def run(q, split, M, expected_fixed):
    p, n = 2, 11 + q
    def in_product(t):
        u, x, c = t
        return (pc(x & ((1 << (2*split))-1)) >= split + u
                and pc(x >> (2*split+1)) + c <= 4-split)

    T = [(u, x, c) for u in range(p+1) for x in masks for c in range(q+1)
         if u+c < 4 and ok((u,x,c), (u,x,c))]
    C = [t for t in T if in_product(t)]
    O = [t for t in T if not in_product(t)]
    def weight(t):
        return comb(p, t[0]) * comb(q, t[2])
    cw, ow = list(map(weight, C)), list(map(weight, O))
    base = sum(cw)
    N = [sum(1 << j for j, t in enumerate(C) if not ok(a, t)) for a in O]
    planes = [sum(1 << j for j, w in enumerate(cw) if (w >> k) & 1)
              for k in range(max(cw).bit_length())]
    @cache
    def cost(D):
        return sum(pc(D & h) << k for k, h in enumerate(planes))

    seeds = {}
    for a, b in combinations(range(len(O)), 2):
        if N[a] & N[b] and ok(O[a], O[b]):
            D = N[a] | N[b]
            key = (-ow[a]-ow[b], a, b)
            if D not in seeds or key < seeds[D]:
                seeds[D] = key
    ranked = nsmallest(32, ((cost(D)+neg, a, b, D)
                            for D, (neg, a, b) in seeds.items()))
    rows = []
    best = None
    for _, a, b, D in ranked:
        pool = [j for j, neighborhood in enumerate(N) if not neighborhood & ~D]
        assert 2 <= len(pool) <= 17
        adj = [sum(1 << k for k, y in enumerate(pool) if k != j and ok(O[x], O[y]))
               for j, x in enumerate(pool)]
        cheap_bound = sum(ow[x] for x in pool) - min(cost(N[x]) for x in pool)
        count = 0
        local = fixed = -10**6

        def visit(candidates, selection, removed, added):
            nonlocal count, local, fixed, best
            while candidates:
                bit = candidates & -candidates
                candidates ^= bit
                j = bit.bit_length() - 1
                x = pool[j]
                rem = removed | N[x]
                val = added + ow[x]
                sel = selection | bit
                gain = val - cost(rem)
                count += 1
                local = max(local, gain)
                fixed = max(fixed, val-cost(D))
                if best is None or gain > best[0]:
                    best = (gain, [O[pool[k]] for k in bits(sel)],
                            [C[k] for k in bits(rem)], val, cost(rem))
                visit(candidates & adj[j], sel, rem, val)

        visit((1 << len(pool))-1, 0, 0, 0)
        assert fixed <= local <= cheap_bound
        rows.append((count, fixed, local, cheap_bound))

    assert len(rows) == 32 and max(r[1] for r in rows) == expected_fixed
    gain, selected, deleted, val, loss = best
    types = (set(C)-set(deleted)) | set(selected)
    F = [z for z in range(1 << n)
         if (p-pc(z & 3), (z >> p) & 511, pc(z >> 11)) in types]
    mi, mu = n, 0
    for j, x in enumerate(F):
        for k in range(j+1):
            y = F[k]
            mi, mu = min(mi, pc(x & y)), max(mu, pc(x | y))
    assert len(F) == base + val - loss and mi >= p and mu <= n-q
    print((n,p,q), "product", M, "base", base, "target", M+1-base)
    print("compatible nonempty selections counted across pools (with multiplicity):",
          sum(r[0] for r in rows))
    print("best fixed-D gain:", expected_fixed,
          "restored-deletion best gains by pool:", sorted(Counter(r[2] for r in rows).items()))
    print("largest total pool weight minus cheapest individual deletion:", max(r[3] for r in rows),
          "pools excluded by that bound alone:", sum(r[3] < M+1-base for r in rows))
    print("best restored trade: added, deleted, net, size, min-intersection, max-union:",
          val, loss, gain, len(F), mi, mu)
    print("selected:", selected)
    print("deleted:", deleted)

run(2, 2, 968, -41)
run(3, 1, 1300, -43)
```
