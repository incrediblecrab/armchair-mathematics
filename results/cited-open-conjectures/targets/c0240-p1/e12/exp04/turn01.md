```python
from collections import Counter
from itertools import product

N = 21
ALL = (1 << N) - 1
TARGET = 8193

# Bit i denotes (i mod 7, i mod 3); translation by t rotates bits by t.
def shift(m, t):
    return ((m << t) & ALL) | (m >> (N - t))

def test(a, b):
    D = sum(1 << i for i in range(N)
            if i % 7 in (0, 1, 3)
            or (i % 7 == 2 and i % 3 in (0, 1))
            or (i % 7 == 4 and i % 3 == a)
            or (i % 7 == 5 and i % 3 == b))
    assert D.bit_count() == 13

    placements = {}
    for t in range(N):
        block = shift(D, t)
        h = block
        while True:
            placements[h] = placements.get(h, 0) | (1 << t)
            if h == 0:
                break
            h = (h - 1) & block

    w = Counter(placements.values())
    assert sum(m.bit_count() * v for m, v in w.items()) == 21 * 8192
    assert all(w[shift(m, 1)] == v for m, v in w.items())
    assert sum(v for m, v in w.items() if m & 1) == 8192

    # A clique containing a singleton mask lies in a star. Otherwise pick
    # a minimum-cardinality mask A, up to translation. Every member meets A.
    reps = [m for m in w if m.bit_count() >= 2
            and m == min(shift(m, t) for t in range(N))]
    largest_raw = largest_bound = raw_survivors = 0
    unresolved = []
    for A in reps:
        k = A.bit_count()
        pool = [m for m in w if m & A and m.bit_count() >= k]
        raw = sum(w[m] for m in pool)
        largest_raw = max(largest_raw, raw)
        bound = raw
        if raw >= TARGET:
            raw_survivors += 1
            # Partition the pool into classes of pairwise disjoint masks.
            # An intersecting clique takes at most the heaviest in each.
            unions = []
            bound = 0
            for m in sorted(pool, key=lambda m: (-w[m], m.bit_count(), m)):
                for j, u in enumerate(unions):
                    if not (u & m):
                        unions[j] |= m
                        break
                else:
                    unions.append(m)
                    bound += w[m]
        largest_bound = max(largest_bound, bound)
        if bound >= TARGET:
            unresolved.append((A, k, raw, bound))
    print((a, b), "holes", len(placements), "masks", len(w),
          "anchor_orbits", len(reps), "max_raw", largest_raw,
          "raw_survivors", raw_survivors, "max_bound", largest_bound,
          "unresolved", len(unresolved), unresolved[:4], flush=True)

for a, b in product(range(3), repeat=2):
    test(a, b)
```
