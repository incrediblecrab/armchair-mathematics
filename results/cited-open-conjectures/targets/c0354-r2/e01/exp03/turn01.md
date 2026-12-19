```python
from collections import defaultdict
from itertools import combinations, product
from math import comb

def tail(m, t):
    return sum(comb(m, j) for j in range((m + t) // 2, m + 1))

def triples(center, t, n):
    return list(combinations(
        [x for x in range(center - 8, center + 9, 4) if t <= x <= n], 3
    ))

def rank_counts(n, p, q, L, R):
    prefix = {l: (l + p) // 2 for l in L}
    suffix = {n - r: (r - q) // 2 for r in R}
    steps = []
    prev = 0
    for c in sorted(set(prefix) | set(suffix) | {n}):
        d = c - prev
        steps.append((c, d, [comb(d, h) for h in range(d + 1)]))
        prev = c

    counts = []
    for k in range(n + 1):
        dp = {(0, 0, 0): 1}
        for c, d, weights in steps:
            nxt = defaultdict(int)
            for (j, u, v), ways in dp.items():
                for h in range(max(0, k - (n - c) - j), min(d, k - j) + 1):
                    s = j + h
                    U = min(2, u + (c in prefix and s >= prefix[c]))
                    V = min(2, v + (c in suffix and k - s <= suffix[c]))
                    nxt[s, U, V] += ways * weights[h]
            dp = nxt
        assert sum(dp.values()) == comb(n, k)
        counts.append(dp.get((k, 2, 2), 0))
    return counts

def verify_winner(n, p, q, L, R):
    # Independent count: test actual ones/zeros on each interval profile.
    cuts = sorted({0, n, *L, *(n - r for r in R)})
    widths = [b - a for a, b in zip(cuts, cuts[1:])]
    rows = [[comb(d, h) for h in range(d + 1)] for d in widths]
    li = [cuts.index(l) for l in L]
    ri = [cuts.index(n - r) for r in R]
    counts = [0] * (n + 1)
    for hs in product(*(range(d + 1) for d in widths)):
        if sum(2 * sum(hs[:i]) >= l + p for i, l in zip(li, L)) < 2:
            continue
        if sum(2 * (r - sum(hs[i:])) >= r + q for i, r in zip(ri, R)) < 2:
            continue
        ways = 1
        for row, h in zip(rows, hs):
            ways *= row[h]
        counts[sum(hs)] += ways
    return counts

for n, p, q in [(29, 2, 2), (36, 2, 5), (37, 4, 4)]:
    eps = (n - p - q) % 2
    products = {}
    for a in range(p, n - eps - q + 1, 2):
        b = n - eps - a
        products[a, b] = (1 << eps) * tail(a, p) * tail(b, q)
    M = max(products.values())
    splits = [ab for ab, size in products.items() if size == M]
    templates = sorted({(L, R) for a, b in splits
                        for L in triples(a, p, n) for R in triples(b, q, n)})
    best = -1
    winners = []
    ties = above = 0
    for L, R in templates:
        ranks = rank_counts(n, p, q, L, R)
        size = sum(ranks)
        ties += size == M
        above += size > M
        if size > best:
            best, winners, best_ranks = size, [(L, R)], ranks
        elif size == best:
            winners.append((L, R))
    assert verify_winner(n, p, q, *winners[0]) == best_ranks
    print((n, p, q), "maximizing splits:", splits, "M:", M)
    print("templates:", len(templates), "equal to M:", ties, "above M:", above)
    print("best size:", best, "M - best:", M - best, "best (prefix, suffix):", winners)
    print("rank counts k=0..n for first winner:", best_ranks, flush=True)
```
