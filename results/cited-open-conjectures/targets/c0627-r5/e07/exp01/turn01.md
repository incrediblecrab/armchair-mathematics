```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod

# In a crossing augmentation, quotient by the untouched span W0 and translate
# the unmatched coset to {0,1}. The old pair and that line span at most a plane.
def span(vectors):
    s = {0}
    for v in vectors:
        s |= {z ^ v for z in s}
    return s

crossings = map_checks = 0
for a in (2, 3):
    b = a ^ 1
    for unmatched in product(range(2), repeat=3):
        eligible = [(u, v) for u, v in combinations(unmatched, 2) if u == v]
        assert eligible
        for u, v in eligible:
            new = (a ^ u, b ^ v)
            assert span(new) == {0, 1, 2, 3}
            crossings += 1
            # Every induced doubling map modulo the image of W0 is represented
            # up to relabeling its image (the local domain has dimension two).
            for f1, f2 in product(range(4), repeat=2):
                f = (0, f1, f2, f1 ^ f2)
                assert f[1] in span(f[z] for z in new)
                map_checks += 1
print("crossings and induced-map checks:", crossings, map_checks)

for n in (2, 4):
    Q = list(product(range(n), range(2)))
    zero = (0, 0)
    def sub(v, u):
        return ((v[0] - u[0]) % n, v[1] ^ u[1])
    def residue(v):
        return (v[0] % 2, v[1])
    def weighted_sum(profile, points):
        return tuple(sum(i * v[j] for i, v in zip(profile, points)) % m
                     for j, m in enumerate((n, 2)))

    profiles = [(p, prod(comb(3, j) for j in p))
                for p in product(range(4), repeat=4) if sum(p) == n]
    cases = flips = 0
    restricted_counts, unrestricted_counts = Counter(), Counter()
    for a, b, c, d in product(Q, repeat=4):
        x, y = sub(b, a), sub(d, c)
        if residue(x) == zero or residue(x) != residue(y):
            continue
        if n == 4 and x[0] % 2 == 0:
            continue  # the deleted directions must generate 2Q by doubling
        if residue(sub(c, a)) in (zero, residue(x)):
            continue  # the pairs must lie on opposite sides
        if y != x:
            assert sub(c, d) == x
            c, d = d, c
            flips += 1
        points = (a, b, c, d)
        left = (n - 1) // 2
        right = n - 1 - left
        slots = [(0, 1)] * left + [(2, 3)] * right + [(0, 2)]
        allocated = Counter(i for slot in slots for i in slot)
        assert max(allocated.values()) <= 3
        restricted = Counter()
        for bits in product(range(2), repeat=len(slots)):
            chosen = Counter(slot[bit] for slot, bit in zip(slots, bits))
            restricted[weighted_sum([chosen[i] for i in range(4)], points)] += 1
        unrestricted = Counter()
        for p, ways in profiles:
            unrestricted[weighted_sum(p, points)] += ways
        assert set(restricted) == set(unrestricted) == set(Q)
        assert sum(unrestricted.values()) == comb(12, n)
        restricted_counts.update(restricted.values())
        unrestricted_counts.update(unrestricted.values())
        cases += 1
    print(f"C{n} x C2: ordered configurations={cases}, reversals={flips}, length={n}")
    print("  switch witnesses per target -> frequency:", sorted(restricted_counts.items()))
    print("  all indexed witnesses per target -> frequency:", sorted(unrestricted_counts.items()))
```
