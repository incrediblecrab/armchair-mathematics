```python
from functools import cache
from itertools import combinations, product
from math import comb

p = 998244353
parameters = [
    (d, L, sites, lengths)
    for d in (3, 4)
    for L in range(d + 3, d + 7)
    for sites in combinations(range(1, L - 2), d)
    for lengths in product((1, 2), repeat=d)
]
assert len(parameters) == 1176

def order(d, L, sites, lengths):
    return 1 + 2**(d-1) * L + 2**(d-2) * sum(lengths)

def arm_groups(d, L, sites, lengths):
    groups = [[], []]
    for mask in range(1 << d):
        profile = [0] * L
        for j, (s, r) in enumerate(zip(sites, lengths)):
            if mask & (1 << j):
                profile[s - 1] = r
        groups[mask.bit_count() % 2].append(tuple(profile))
    return groups

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(x % p for x in out)

def evaluator(q):
    nmax = max(order(*t) for t in parameters)
    inv = tuple(pow(1 - pow(q, k, p), -1, p) for k in range(1, nmax + 1))

    def sum_root_colors(g):
        # The fixed-root series is z*g(z); sum z^k over z=q^c, c>=0.
        assert len(g) <= len(inv)
        return sum(a * b for a, b in zip(g, inv)) % p

    @cache
    def arm(profile):
        # Response to a parent of color c: P_arm - F_arm(q^c).
        if not profile:
            return (1,)
        g = arm(profile[1:])
        if profile[0]:
            g = multiply(g, arm((0,) * profile[0]))
        return (sum_root_colors(g),) + tuple(-x % p for x in g)

    def hub(profiles, n):
        g = (1,)
        for profile in profiles:
            g = multiply(g, arm(profile))
        assert len(g) == n
        return sum_root_colors(g)

    return hub

hubs = [evaluator(q) for q in (3, 9)]
stats = {}
survivors = []
for t in parameters:
    d, L, sites, lengths = t
    n = order(*t)
    even, odd = arm_groups(*t)
    values = [(hub(even, n), hub(odd, n)) for hub in hubs]
    diffs = [(a - b) % p for a, b in values]
    row = stats.setdefault((d, L), [0, 0, 0, 1, 1])
    row[0] += 1
    for i, delta in enumerate(diffs):
        row[1 + i] += (delta == 0)
        row[3 + i] = row[3 + i] * delta % p
    if not any(diffs):
        survivors.append(t)
    if row[0] == 1 and L == d + 3:
        print("example (d,L,sites,lengths), n, (even,odd) at q=3,9:", t, n, values)

print("d L pairs ties_3 ties_9 product(even-odd)_3 product(even-odd)_9")
for (d, L), row in stats.items():
    assert row[0] == comb(L - 3, d) * 2**d
    print(d, L, *row)
print("ties at both evaluations:", survivors)
```
