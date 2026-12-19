```python
from collections import Counter
from fractions import Fraction
from itertools import combinations

def mask(xs):
    return sum(1 << x for x in xs)

def submasks(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & s

D = (0, 1, 2, 3, 4, 5, 6, 8, 9, 11)
H = [mask((x+t) % 33 for x in D) for t in range(33)]
F = [mask((q, q+11, q+22)) for q in range(11)]
Q = (1 << 11) - 1
assert len(set(H)) == 33

def project(x):
    return mask(q for q, f in enumerate(F) if x & f)

# M[X] records precisely the shifts witnessing compatibility with X itself.
M = {}
for t, h in enumerate(H):
    for x in submasks(h):
        M[x] = M.get(x, 0) | (1 << t)
print("Distinct omissions by number of hosts:", sorted(Counter(
    m.bit_count() for m in M.values()).items()))

assert all(sorted((h & f).bit_count() for f in F) ==
           [0, 0] + [1]*8 + [2] for h in H)
pairs_checked = host_intersections_checked = 0
for q, f in enumerate(F):
    points = (q, q+11, q+22)
    shifts = []
    for a, b in combinations(points, 2):
        m = M[(1 << a) | (1 << b)]
        assert m.bit_count() == 1
        shifts.append(m.bit_length()-1)
        pairs_checked += 1
    assert len(set(shifts)) == 3
    for s, t in combinations(shifts, 2):
        assert not (H[s] & H[t] & ~f)
        host_intersections_checked += 1
    if q == 0:
        print("Fiber 0: unique shifts for pairs (0,11),(0,22),(11,22):", shifts)
print("Unique-host pairs and off-fiber disjointness checks:",
      pairs_checked, host_intersections_checked)

P = set(map(project, H))
edges = {Q ^ p for p in P}
assert edges == {mask(((7+t) % 11, (10+t) % 11)) for t in range(11)}
fits = [any((x & ~p) == 0 for p in P) for x in range(Q+1)]

# Four quotient masks whose distinct pairwise XORs fit no projected host.
# Their XOR-translates partition the support space into incompatible quartets.
colors = [0]*11
for j in range(11):
    colors[(3*j) % 11] = 3 if j == 10 else 1 + j % 2
code = [mask(i for i, c in enumerate(colors) if (a & c).bit_count() % 2)
        for a in range(4)]
assert len(set(code)) == 4 and all(not fits[a ^ b] for a, b in combinations(code, 2))
cosets = Counter(min(x ^ c for c in code) for x in range(Q+1))
assert set(cosets.values()) == {4} and len(cosets) == 512
print("Quotient XOR certificate (bit i = residue i):", code,
      "; incompatible quartets:", len(cosets))

# For each set K of tripled fibers, count every support that survives
# compatibility with its singletons, without requiring the survivors to
# be mutually compatible. This gives an upper bound, not a clique search.
profiles = Counter()
best = {}
for K in range(Q+1):
    singles = [1 << i for i in range(11) if K >> i & 1]
    k = len(singles)
    survivors = [x for x in submasks(Q ^ K)
                 if fits[x] and all(fits[x | s] for s in singles)]
    if k == 2:
        n8 = sum(x.bit_count() == 8 for x in survivors)
        n9 = sum(x.bit_count() == 9 for x in survivors)
        assert n8 <= 1 and n9 == 0
        profiles[n8, n9, len(survivors)+k] += 1
    support_cap = min(len(cosets), len(survivors)+k)
    lift_cap = 2*support_cap + k - 1
    best[k] = max(best.get(k, 0), lift_cap)

print("Two tripled fibers: (surviving 8-sets, 9-sets, total candidate supports)"
      " -> number of pairs:", sorted(profiles.items()))
print("Omission upper bounds by exact number of tripled fibers:", sorted(best.items()))
assert max(best[k] for k in range(2, 12)) <= 1020
assert max(best.values()) <= 1024

canonical = list(submasks(H[0]))
assert all(M[x] & 1 for x in canonical)
assert len(canonical) == 1024
print("Attained size and density (every canonical pair has witness shift 0):",
      len(canonical), Fraction(len(canonical), 1 << 33))
```
