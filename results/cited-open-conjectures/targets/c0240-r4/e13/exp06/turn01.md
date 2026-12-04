```python
from collections import Counter
from itertools import product, combinations, combinations_with_replacement
from math import prod

q, a = 11, 4
F = (0, 1, a)
h = a + 1
L = [sum(1 << ((v + x) % 7) for x in (0, 1, 3)) for v in range(7)]
mult = Counter(sum(1 << v for v in range(7) if not u & ~L[v])
               for u in range(128))
states = [127] + sorted(set(mult) - {127})  # empty row has state index zero
assert sorted(mult.values()) == [1]*8 + [4]*7 + [92]

blocks = [(tuple((t+x) % q for x in F), (t+h) % q, v)
          for t in range(q) for v in range(7)]
normalized = [k for k, (f, r, v) in enumerate(blocks)
              if 0 in f or (r == 0 and L[v] & 1)]
assert len(normalized) == 24

def row_data(r, j, s):
    m = sum(1 << k for k, (f, p, v) in enumerate(blocks)
            if j == 0 or r in f or (r == p and s & (1 << v)))
    return (j << (4*r), m, mult[s])

rows = [[row_data(r, j, s) for j, s in enumerate(states)] for r in range(q)]
seen, weights = set(), Counter()
thin = 0
for k in normalized:
    f, p, v = blocks[k]
    partial = [rows[p][j] for j, s in enumerate(states) if s & (1 << v)]
    for x, y, z, u in product(*(rows[r] for r in f), partial):
        key = x[0] | y[0] | z[0] | u[0]
        if key in seen:
            continue
        seen.add(key)
        mask = x[1] & y[1] & z[1] & u[1]
        assert mask & (1 << k)
        w = x[2]*y[2]*z[2]*u[2]
        weights[mask] += w
        if not (x[0] and y[0] and z[0] and u[0]):
            thin += w
assert all(sum(w for m, w in weights.items() if m & (1 << k)) == 2**24
           for k in normalized)
print("q,a:", q, a, "deduplicated profiles:", len(seen), "full masks:", len(weights),
      "pool weight:", sum(weights.values()), "at most three occupied rows:", thin)

# If no hole occupies four rows, normalize a point of any nonempty hole to zero.
# Each other hole lies in one of four horizontal orientations through that point.
fit = sum(mult.values()) - mult[0]
thin_one = 128**3 * fit - 127**3 * (fit - 1)
print("three-row upper bounds: exact normalized pool =", thin,
      "uniform four-orientation bound =", 4*thin_one)
assert thin <= 4*thin_one < 2**24

# Otherwise a four-row hole forces EVERY hole onto its four rows. Construct
# a diagonal XOR code there: every nonzero difference must fail every Fano line
# in all four rows, whereas a translate of D has only three full rows.
C = {0}
for t in range(7):
    g = sum(1 << ((t-x) % 7) for x in (0, 1, 3))
    C |= {c ^ g for c in C}
assert all((x ^ y) in C for x in C for y in C)
assert all(c & ~l for c in C - {0} for l in L)
assert len(C) == 16
wide_bound = 2**28 // len(C)
print("diagonal code (7-bit row integers):", sorted(C),
      "four-row coset upper bound:", wide_bound)

# Seven maximal holes: all three full rows plus one point on row h.
maximal = [set(product(F, range(7))) | {(h, i)} for i in range(7)]
actual = [set(product(f, range(7))) | {(p,j) for j in range(7) if L[v] >> j & 1}
          for f,p,v in blocks]
W = [{k for k,d in enumerate(actual) if X <= d} for X in maximal]
pair_counts = Counter(len(W[i] & W[j])
                      for i,j in combinations_with_replacement(range(7), 2))
assert min(pair_counts) > 0 and not set.intersection(*W)
lower = 128**3 * (1 + len(maximal))
assert lower == wide_bound and thin < lower
print("maximal-pair witness multiplicities (including diagonals):", dict(pair_counts))
print("nonprincipal lower bound:", lower, "unrestricted optimum:", max(lower, thin),
      "density: 2^-%d" % (7*q-24))
```
