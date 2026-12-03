```python
from collections import Counter
from itertools import combinations, permutations
from math import comb

V = tuple(range(4))
edges = tuple(combinations(V, 2))
orders = tuple(permutations(V))
types = Counter()
viable = 0

for orientation in range(64):
    arc = set()
    for i, (a, b) in enumerate(edges):
        arc.add((a, b) if orientation >> i & 1 else (b, a))
    paths = [p for p in orders if all(e in arc for e in zip(p, p[1:]))]
    cycle = next((p for p in paths if (p[-1], p[0]) in arc), None)
    if cycle:
        bins = [cycle[i:] + cycle[:i] for i in range(4)]
    else:
        bins = paths
        assert len(bins) <= 3
    assert len(bins) <= 4 and all(p in paths for p in bins)

    members = [[] for _ in bins]
    for mask in range(16):  # bit v means anchor -> v
        def closes(p):
            return bool(mask >> p[0] & 1) and not (mask >> p[-1] & 1)
        eligible = [i for i, p in enumerate(bins) if closes(p)]
        extended = arc | {((4, v) if mask >> v & 1 else (v, 4)) for v in V}
        ham = any(all(e in extended for e in zip((4,) + p, p + (4,)))
                  for p in orders)
        assert bool(eligible) == ham
        if eligible:
            members[eligible[0]].append(mask)
            viable += 1
    for p, group in zip(bins, members):
        for x in group:
            for y in group:
                assert (x >> p[0] & 1) and not (y >> p[-1] & 1)
    types[bool(cycle), len(bins), sum(map(len, members))] += 1

print("Local histogram (has 4-cycle, bins, viable patterns):", sorted(types.items()))
print("Five-vertex orientations checked: 1024; Hamiltonian:", viable)

def min_collisions(H, B):
    t, s = divmod(H, B)
    return B * comb(t, 2) + s * t

def bin_bounds(r):
    # A vertex is a source in at most M transversals, likewise a sink.
    M = (r // 2)**2 * ((r + 1) // 2)**2
    H0 = (3*r**5 + 7) // 8
    H1 = r**5 - 10*r*M
    assert H1 >= H0
    upper = comb(r, 2)*r**3
    return (min_collisions(H0, 4*r**4) - upper,
            min_collisions(H1, 4*r**4) - upper)

def qmax(r):
    factors = [(comb(r-d, 2), d*(r-d), comb(d, 2)) for d in range(r+1)]
    best, winners, count = -1, [], 0
    for a in range(r+1):
        for b in range(a, r+1):
            for c in range(b, r+1):
                d = 2*r - a - b - c
                if not c <= d <= r:
                    continue
                ds = (a, b, c, d)
                p = [1]
                for i in ds:
                    f = factors[i]
                    q = [0]*(len(p)+2)
                    for h, n in enumerate(p):
                        for j in range(3):
                            q[h+j] += n*f[j]
                    p = q
                assert sum(p) == comb(r, 2)**4
                Q = 4*(p[0]+p[1]+p[7]+p[8]) + p[2]+p[6]
                if Q > best:
                    best, winners = Q, []
                if Q == best:
                    winners.append(ds)
                count += 1
    return best, winners, count

print("r | bin excess (3/8, integer source bound) | #profiles | max Q | maximizing profiles | 4*C(r,2)^4-10*maxQ")
remaining = []
for r in range(2, 40):
    e0, e1 = bin_bounds(r)
    Q, ds, n = qmax(r)
    gap = 4*comb(r, 2)**4 - 10*Q
    print(r, (e0, e1), n, Q, ds, gap, sep=" | ")
    if e1 <= 0 and gap <= 0:
        remaining.append(r)
print("Survive both bounds:", remaining)
print("First surviving r:", min(remaining, default=None))
assert 9*39**2 - 352*39 + 256 > 0 and 18*39 - 352 > 0
```
