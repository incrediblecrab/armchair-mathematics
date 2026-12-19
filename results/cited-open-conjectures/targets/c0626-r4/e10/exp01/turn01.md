```python
from itertools import combinations, product
from collections import Counter
from math import comb, prod

# In a 12-avoiding sequence of length 23, a 4-zero is also forbidden:
# after removing it, apply D(G + C4)=15 to 15 remaining terms tagged by
# length 1. A zero of length 8 or 12 finishes. A second 4-zero leaves
# 15 terms, where any of 4,8,12 finishes using the two disjoint 4-zeros.

def consistent(sizes, ones, patterns):
    # Every pattern selects a multiple of four at each projected site,
    # so its Q-sum is zero regardless of the actual fifth point.
    caps = tuple(c for m, h in zip(sizes, ones) for c in (m-h, h))
    rows = []
    for pat in patterns:
        choices = [
            [(t-b, b) for b in range(max(0, t-(m-h)), min(t, h)+1)]
            for m, h, t in zip(sizes, ones, pat)
        ]
        for pairs in product(*choices):
            if sum(b for a, b in pairs) % 2 == 0:
                rows.append(tuple(x for pair in pairs for x in pair))

    partial = [any(0 < r[i] < c for r in rows) for i, c in enumerate(caps)]
    piv = {}
    for r in rows:
        eq = 1  # bit 0 is the RHS
        for i, (x, c) in enumerate(zip(r, caps)):
            coeff = (x & 1) if partial[i] else int(x == c and c > 0)
            eq |= coeff << (i+1)
        while eq > 1:
            p = eq.bit_length()-1
            if p not in piv:
                piv[p] = eq
                break
            eq ^= piv[p]
        if eq == 1:
            return False
    return True

# If a site has at least six terms, use any six of them.
six = [h for h in range(7) if consistent((6,), (h,), [(4,)])]
print("Six-term site: feasible first-bit splits out of 7:", six)

# Otherwise at least three sites have five terms each. Use only these
# 15 indices: rule out 4 at one site and 4+4+4 across all three.
patterns = [(4,0,0), (0,4,0), (0,0,4), (4,4,4)]
triple = [h for h in product(range(6), repeat=3)
          if consistent((5,5,5), h, patterns)]
print("Three five-term sites: feasible splits out of 216:", triple)

# Independent indexed coefficient DP for the local mechanism.
def count4(labels):
    d = [[0]*4 for _ in range(5)]
    d[0][0] = 1
    for bitpair in labels:
        for t in range(4, 0, -1):
            for x in range(4):
                d[t][x ^ bitpair] += d[t-1][x]
    assert sum(d[4]) == comb(len(labels), 4)
    return tuple(d[4])

for m in (5, 6):
    from itertools import combinations_with_replacement
    free = Counter()
    for labels in combinations_with_replacement(range(4), m):
        d = count4(labels)
        if d[0] == 0:
            free[tuple(i for i, n in enumerate(d) if n)] += 1
    print(m, "terms: 4-zero-free label multisets by attainable 4-sums:", dict(free))

base = {(0,0,0), (1,0,0), (0,1,0), (0,0,1)}
points = set(product(range(4), repeat=3)) - base
profiles = Counter()
splits = Counter()
for cuts in combinations(range(1,23), 4):
    b = (0,) + cuts + (23,)
    m = tuple(y-x for x,y in zip(b,b[1:]))
    if max(m) >= 6:
        key = "six-term site"
    else:
        assert m.count(5) >= 3
        key = str(tuple(sorted(m)))
    profiles[key] += len(points)
    splits[key] += len(points) * prod(x+1 for x in m)
assert sum(profiles.values()) == 60*comb(22,4)
print("Covered (v,m) by branch:", dict(profiles))
print("Covered first-bit count vectors by branch:", dict(splits))
print("Totals:", sum(profiles.values()), sum(splits.values()))
print("Full family excluded:", not six and not triple)
```
