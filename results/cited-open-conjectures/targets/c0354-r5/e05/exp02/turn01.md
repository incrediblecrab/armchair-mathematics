```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb
import numpy as np

def experiment(n, t):
    movable = tuple(range(n // 2 - 1, n // 2 + 3))

    def tail(s):
        return sum(comb(s, j) for j in range((s - t) // 2 + 1))

    benchmarks = {}
    for d in range(t, n - t + 1):
        x = d - (d - t) % 2
        y = n - d - (n - d - t) % 2
        benchmarks[x, y] = (1 << (n - x - y)) * tail(x) * tail(y)
    M = max(benchmarks.values())
    print(f"\nn={n}, p=q={t}, movable={movable}")
    print("All effective splits and product sizes:", benchmarks, "target:", M + 1)

    @cache
    def weight(layer):
        if layer is None:
            return 0
        k, m, b = layer
        return sum(comb(m, i) * comb(n - m, k - i)
                   for i in range(max(b, k + m - n, 0), min(k, m) + 1))

    @cache
    def profiles(layer, edges):
        k, m, b = layer
        sizes = tuple(v - u for u, v in zip(edges, edges[1:]))
        cut = edges.index(m)
        return np.array([a for a in product(*(range(s + 1) for s in sizes))
                         if sum(a) == k and sum(a[:cut]) >= b], dtype=np.int16)

    @cache
    def minimum(L, R):
        k, m, b = L
        l, r, c = R
        edges = tuple(sorted({0, m, r, n}))
        A, B = profiles(L, edges), profiles(R, edges)
        excess = A[:, None, :] + B[None, :, :] - np.diff(edges)
        I = int(np.maximum(excess, 0).sum(axis=2).min())
        assert I == max(0, k + l - n, b + c - max(m, r))
        return I

    @cache
    def compatible(L, R):
        if L is None or R is None:
            return True
        return minimum(L, R) >= max(t, L[0] + R[0] - n + t)

    for (x, y), seed_total in benchmarks.items():
        if seed_total != M:
            continue
        assert x + y + 1 == n
        h, c = (x + t) // 2, (y - t) // 2
        # X=[x], free coordinate x+1, Y=last y coordinates.
        # Rank k requires prefix counts >=h at x and >=k-c at x+1.
        # The stronger quota implies the other because the cuts are adjacent.
        def seed_layer(k):
            L = (k, x, h) if k - c <= h else (k, x + 1, k - c)
            return L if weight(L) else None

        seed = tuple(seed_layer(k) for k in range(n + 1))
        assert sum(map(weight, seed)) == M
        fixed = tuple(L for k, L in enumerate(seed) if k not in movable and L is not None)
        assert all(compatible(L, R) for L, R in combinations_with_replacement(fixed, 2))
        base = sum(map(weight, fixed))
        choices = []
        changed = {}
        for k in movable:
            group = [None]
            for m in range(5, 13):
                for b in range(max(0, k + m - n), min(k, m) + 1):
                    L = (k, m, b)
                    if compatible(L, L) and all(compatible(L, F) for F in fixed):
                        group.append(L)
            assert seed[k] in group
            choices.append(group)
            for L in group:
                S = seed[k]
                same = L == S
                if L is not None and S is not None and weight(L) == weight(S):
                    # Equal sizes and L contained in S imply identical layers.
                    _, m, b = L
                    _, r, d = S
                    same = max(0, k + r - n, b - max(0, m - r)) >= d
                changed[k, L] = int(not same)

        counts = [0] * 5
        best = [-1] * 5
        ties = [0] * 5
        witness = [None] * 5

        def visit(i, chosen, size, edits):
            if i == 4:
                counts[edits] += 1
                if size > best[edits]:
                    best[edits], ties[edits], witness[edits] = size, 1, chosen
                elif size == best[edits]:
                    ties[edits] += 1
                return
            for L in choices[i]:
                if all(compatible(R, L) for R in chosen):
                    visit(i + 1, chosen + (L,), size + weight(L),
                          edits + changed[movable[i], L])

        visit(0, (), base, 0)
        print(f"Seed (x,free,y)=({x},1,{y}); fixed size={base};",
              "surviving choices incl. empty=", tuple(map(len, choices)))
        print("Changed ranks | compatible tuples | best total | number attaining")
        for d in range(5):
            print(d, counts[d], best[d], ties[d])
        for label, d in (("overall", max(range(5), key=best.__getitem__)),
                         ("changed", max(range(1, 5), key=best.__getitem__))):
            W = witness[d]
            if W is None:
                continue
            full = tuple(sorted(fixed + tuple(L for L in W if L is not None)))
            pairs = tuple(combinations_with_replacement(full, 2))
            min_int = min(minimum(L, R) for L, R in pairs)
            min_omit = min(n - L[0] - R[0] + minimum(L, R) for L, R in pairs)
            assert min_int >= t and min_omit >= t and sum(map(weight, full)) == best[d]
            print(label, "choices:", W, "weights:", tuple(map(weight, W)),
                  "total:", best[d], "delta vs best product:", best[d] - M,
                  "min intersection/omission:", (min_int, min_omit))
            if best[d] > M:
                print("Certificate rank order:", tuple(L[0] for L in full))
                print("Upper triangular pairwise intersection minima:",
                      [[minimum(L, R) for R in full[i:]] for i, L in enumerate(full)])

for case in ((17, 3), (19, 4)):
    experiment(*case)
```
