```python
from itertools import combinations, pairwise
from math import comb
from collections import Counter

def rank(x):
    for shift in (1, 2, 4, 8, 16, 32, 64):
        x ^= x >> shift
    return x

def gray(r):
    return r ^ (r >> 1)

def projected_ranks(n):
    bit = [1 << p for p in range(n)]
    ranks, counts = [], []
    for k in (2, 3, 4, 5):
        start = len(ranks)
        # A first word starts at a longest zero run, so its last bit is 1.
        # Positions here count from the LSB; tail lists the other ones.
        for tail in combinations(range(1, n), k - 1):
            lead = n - 1 - tail[-1]
            gaps = tuple(b - a - 1 for a, b in zip((0,) + tail, tail))
            if max(gaps) > lead:
                continue
            x = 1 + sum(bit[p] for p in tail)
            r = rank(x)
            # Every tied internal gap gives a rival ending at its upper one.
            if any(rank((x >> p) | ((x & (bit[p] - 1)) << (n - p))) < r
                   for p, gap in zip(tail, gaps) if gap == lead):
                continue
            ranks.append(r)
        counts.append(len(ranks) - start)
        assert counts[-1] * n == comb(n, k)
    ranks.sort()
    assert all(a < b for a, b in pairwise(ranks))
    return ranks, counts

def rotation_distance(x, y, n):
    mask = (1 << n) - 1
    return min((x ^ (((y << j) & mask) | (y >> (n - j)))).bit_count()
               for j in range(n))

for n in (83, 97):
    ranks, counts = projected_ranks(n)
    print("n, counts at weights 2..5, total:", n, counts, len(ranks))
    stats, largest, examples = {}, {}, {}
    for i, a in enumerate(ranks):
        x = gray(a)
        k = x.bit_count()
        if k not in (3, 4):
            continue
        assert 0 < i < len(ranks) - 1
        for direction in (-1, 1):
            key = (k, direction)
            s = stats.setdefault(key, Counter())
            b = ranks[i + direction]
            y = gray(b)
            gap = abs(a - b)
            largest[key] = max(largest.get(key, (0, 0, 0)), (gap, a, b))
            d = (x ^ y).bit_count()
            s["sides"] += 1
            s["unit_rank_gap"] += (gap == 1)
            if d != 1:
                q = rotation_distance(x, y, n)
                s["first_word_mismatch"] += 1
                s["graph_mismatch"] += (q != 1)
                examples.setdefault((key, q != 1), (a, b, d, q))
    for key in sorted(stats):
        s = stats[key]
        print("weight, direction, sides, unit rank gaps, first mismatches, graph mismatches:",
              *key, *(s[f] for f in ("sides", "unit_rank_gap", "first_word_mismatch", "graph_mismatch")))
        print("largest (rank difference, anchor, projected neighbor):", largest[key])
    print("mismatch examples (anchor rank, projected neighbor rank, first distance, rotation distance):", examples)
```
