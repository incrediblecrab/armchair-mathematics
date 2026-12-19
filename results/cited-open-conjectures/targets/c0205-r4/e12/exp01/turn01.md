```python
from collections import Counter
from itertools import combinations, product

# Rows 0..9 are heavy tails in the specified order; rows 10..14 are low.
# Bits 0..4 denote a..e. The three light edges use low rows 10,11,12.
H = (1, 1, 3, 2, 2, 4, 12, 8, 24, 16)
s = (3, 3, 3, 4, 4)
pc = int.bit_count
heavy_indeg = tuple(sum(bool(h & (1 << j)) for h in H) for j in range(5))
# The high rows have 13 + (4*10 - 3) = 50 entries, hence exactly 5 each.
assert sum(map(pc, H)) + 4*10 - 3 == 5*10
lowcols_needed = tuple(5 - pc(h) for h in H)

# Necessary domains for a tight private-neighbor witness X of size <=3.
# Use lower bounds for each half of N(X), allowing the unknown entries
# to overlap as much as possible. Thus rejection excludes all completions.
def small_witnesses(u, j):
    out = {t: [] for t in (1, 2, 3)}
    for t in out:
        for rest in combinations([r for r in range(15) if r != u], t-1):
            X = (u,) + rest
            if any(r < 10 and H[r] & (1 << j) for r in rest):
                continue
            high_union = 0
            for r in X:
                if r < 10:
                    high_union |= H[r]
            # Each included low row must avoid j, whereas u supplies j.
            nh = max([pc(high_union)] + [1+s[r-10] for r in X if r >= 10])
            nl = max([sum(10 <= r < 13 for r in X)] +
                     [lowcols_needed[r] for r in X if r < 10])
            if nh + nl <= t + 3:
                out[t].append(frozenset(X))
    return out

leaves = ((0, 0), (1, 0), (3, 1), (4, 1))
dom = {u: small_witnesses(u, j) for u, j in leaves}
for u, j in leaves:
    print("leaf", u, "->", "abcde"[j], "relaxed X domains by size:",
          {t: [sorted(x) for x in xs] for t, xs in dom[u].items()})
mins = {u: min((t for t, xs in dom[u].items() if xs), default=4) for u, _ in leaves}

opts = [[m for m in range(32) if pc(m) == d] for d in s]
caps = Counter()
total = 0
for L in product(*opts):
    total += 1
    ell = tuple(sum(bool(m & (1 << j)) for m in L) for j in range(5))
    if all(d + l >= 5 for d, l in zip(heavy_indeg, ell)):
        caps[ell[:2]] += 1
assert total == 25000
print("labeled blocks:", total, "with all high-column degrees >=5:", sum(caps.values()))
print("counts by (ordinary entries into a,b):", sorted(caps.items()))

# For any tight private X, Y = (all columns outside N(X)) union {j}
# has size 13-|X| and is a dual tight private witness.
# Same-head X's are disjoint, and same-tail Y's are disjoint:
# two intersecting tight sets would violate Hall on intersection or union
# since their shared private endpoint is missing from N(intersection).
# The union misses >=3 other neighbors of that endpoint (degree >=5).
def profiles(cap, u, v):
    return [(x, y, z) for x in range(mins[u], 13)
                      for y in range(mins[v], 13)
                      for z in range(2, 13) if x+y+z <= cap]

def possible_disjoint(u, x, v, y):
    if x > 3 or y > 3:
        return True  # relaxation: no exclusion based on unenumerated shores
    return any(A.isdisjoint(B) for A in dom[u][x] for B in dom[v][y])

after_sizes = after_domains = 0
surviving_shapes = set()
for (la, lb), multiplicity in caps.items():
    # The common connector 2 has three ordinary low neighbors unavailable
    # to either Y, so (13-za)+(13-zb) <= 15-3.
    shapes = [(A, B) for A in profiles(15-la, 0, 1)
                     for B in profiles(15-lb, 3, 4)
                     if (13-A[2]) + (13-B[2]) <= 12]
    if shapes:
        after_sizes += multiplicity
        surviving_shapes.update((la, lb, A, B) for A, B in shapes)
    if any(possible_disjoint(0, A[0], 1, A[1]) and
           possible_disjoint(3, B[0], 4, B[1]) for A, B in shapes):
        after_domains += multiplicity

print("blocks after joint six-edge shore-size packing:", after_sizes)
print("surviving (la,lb,(X0a,X1a,X2a) sizes,(X3b,X4b,X2b) sizes):",
      sorted(surviving_shapes))
print("blocks after requiring disjoint leaf witnesses:", after_domains)
```
