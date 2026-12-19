```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

fixed = [(0, 0, 0, 0)] + [tuple(int(i == j) for j in range(4)) for i in range(4)]
points = sorted(set(product((0, 1, -1, 3), repeat=4)) - set(fixed))
orbits = Counter()
for u, v in combinations(points, 2):
    # Sorting the four coordinate columns quotients by simultaneous permutations.
    key = min(tuple(sorted(zip(u, v))), tuple(sorted(zip(v, u))))
    orbits[key] += 1
assert sum(orbits.values()) == comb(251, 2)

D = list(compositions(6, 7))
H = list(compositions(2, 7))
assert (len(D), len(H)) == (924, 28)
all_d = (1 << len(D)) - 1
# Bit j means that the indicated residue fits after reserving both blocks.
fits = [[sum(1 << j for j, d in enumerate(D) if r <= 8 - d[i])
         for r in range(9)] for i in range(7)]

def profiles(u, v):
    for a, b in product(range(9), repeat=2):
        basis = tuple((-a*x - b*y) % 9 for x, y in zip(u, v))
        yield ((-sum(basis) - a - b) % 9,) + basis + (a, b)

def interval(r, m):
    if any(x > y for x, y in zip(r, m)):
        return None
    lo = sum(r)
    return lo, lo + 9 * sum((y - x) // 9 for x, y in zip(r, m))

def count_indexed(P, m):
    total, witness = 0, None
    for r in P:
        bounds = interval(r, m)
        if bounds is None or not bounds[0] <= 36 <= bounds[1]:
            continue
        for blocks in compositions((36 - sum(r)) // 9, 7):
            c = tuple(x + 9*b for x, b in zip(r, blocks))
            if all(x <= y for x, y in zip(c, m)):
                total += prod(comb(y, x) for x, y in zip(c, m))
                if witness is None:
                    witness = c
    return total, witness

by_rep, by_raw = Counter(), Counter()
survivor_allocations = counterexamples = 0
example = None
for key, orbit_size in orbits.items():
    u, v = map(tuple, zip(*key))
    P = list(profiles(u, v))
    covered = {18: 0, 27: 0, 36: 0}
    for r in P:
        s = sum(r)
        if s in covered:
            bits = all_d
            for i, x in enumerate(r):
                bits &= fits[i][x]
            covered[s] |= bits

    remaining = all_d
    for s in (36, 27, 18):
        hits = remaining & covered[s]
        n = hits.bit_count()
        by_rep[s] += n
        by_raw[s] += n * orbit_size
        if hits and (example is None or s < example[0]):
            j = (hits & -hits).bit_length() - 1
            example = (s, u, v, D[j])
        remaining &= ~hits
    by_rep[0] += remaining.bit_count()
    by_raw[0] += remaining.bit_count() * orbit_size

    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        d = D[bit.bit_length() - 1]
        for h in H:
            survivor_allocations += 1
            m = tuple(9*b + 8 - x for b, x in zip(h, d))
            intervals = [interval(r, m) for r in P]
            if not any(t is not None and t[0] <= 36 <= t[1] for t in intervals):
                counterexamples += 1
                if counterexamples == 1:
                    assert count_indexed(P, m)[0] == 0
                    print("COUNTEREXAMPLE:", u, v, d, h, m)
                    print("81 rows (rho, attainable interval in steps of 9):", list(zip(P, intervals)))

assert sum(by_rep.values()) == len(orbits) * len(D)
assert sum(by_raw.values()) == comb(251, 2) * len(D)
print("unordered supports, support orbits:", sum(orbits.values()), len(orbits))
print("largest fitting residual length (0 = survivor):")
for s in (36, 27, 18, 0):
    print(s, "representative support/deficits:", by_rep[s], "before symmetry:", by_raw[s])
print("representative allocations needing interval check:", survivor_allocations)
print("representative allocations with N36=0:", counterexamples)
print("total allocations covered before symmetry:", sum(by_raw.values()) * len(H))

if example is not None:
    s, u, v, d = example
    h = (2, 0, 0, 0, 0, 0, 0)
    m = tuple(9*b + 8 - x for b, x in zip(h, d))
    N, c = count_indexed(list(profiles(u, v)), m)
    support = fixed + [u, v]
    coordinate_sums = tuple(sum(n*g[i] for n, g in zip(c, support)) for i in range(4))
    assert sum(m) == 68 and sum(c) == 36 and all(x % 9 == 0 for x in coordinate_sums)
    print("example: largest fitting residual length, u, v, d, h, m:", s, u, v, d, h, m)
    print("exact indexed N36, one selection, integer coordinate sums:", N, c, coordinate_sums)
```
