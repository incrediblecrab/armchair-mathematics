```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

# Reconstruct the seven-satellite screen when the shifts form a coset of the
# order-seven subgroup of Z/28. Do not assume the original generator used it.
# For the rule "add nonpivots with >=3 satellites, retain pivots with >=5",
# even before checking compatibility the resulting family is contained in A3,
# the set of all S containing at least three satellites. Thus |A3| > star
# is necessary. Test this screen over ALL 28-bit B, not just the CRT targets.
def rot(x, j):
    return ((x << j) | (x >> ((7-j) % 7))) & 127

def necklace(x):
    return min(rot(x, j) for j in range(7))

rows = sorted({necklace(x) for x in range(128)})
qmult = Counter(necklace(q) for q in range(128) if q.bit_count() >= 3)
terms = []
for q, mult in sorted(qmult.items()):
    j = q.bit_count()
    coef = mult * (-1)**(j-3) * comb(j-1, 2)
    free = {}
    for r in rows:
        union = 0
        for t in range(7):
            if q & (1 << t):
                union |= rot(r, t)
        free[r] = 7 - union.bit_count()
    terms.append((coef, free))

# Independent row rotations and row permutations need not preserve B's affine
# orbit, but they preserve every satellite-only intersection count used here.
period = {r: len({rot(r, j) for j in range(7)}) for r in rows}
def ways(rs):
    from math import factorial, prod
    return (24 // prod(factorial(v) for v in Counter(rs).values())
            * prod(period[r] for r in rs))

def satellite_count(rs):
    return sum(c * (1 << sum(f[r] for r in rs)) for c, f in terms)

# Cross-check inclusion-exclusion directly for every single-row pattern.
for r in rows:
    direct = sum(sum((s & rot(r, j)) == rot(r, j) for j in range(7)) >= 3
                 for s in range(128))
    assert satellite_count((0, 0, 0, r)) == direct << 21

counts = Counter()
positive = []
for rs in combinations_with_replacement(rows, 4):
    star = 1 << (28 - sum(r.bit_count() for r in rs))
    a3 = satellite_count(rs)
    sign = (a3 > star) - (a3 < star)
    counts[sign, "profiles"] += 1
    counts[sign, "masks"] += ways(rs)
    if sign > 0:
        partial = tuple(r for r in rs if r not in (0, 127))
        crt = (len(partial) == 1 and partial[0].bit_count() in (1, 2)
               and 127 in rs)
        positive.append((rs, star, a3, crt))
assert sum(counts[s, "masks"] for s in (-1, 0, 1)) == 1 << 28
print("order-seven coset screen: (sign of A3-star, profiles, labelled masks)")
for s in (-1, 0, 1):
    print(s, counts[s, "profiles"], counts[s, "masks"])
print("positive profiles by (#full rows, sorted partial row sizes, CRT-covered):")
print(sorted(Counter((rs.count(127),
                      tuple(sorted(r.bit_count() for r in rs if r not in (0, 127))),
                      crt) for rs, star, a3, crt in positive).items()))
outside = [(rs, star, a3) for rs, star, a3, crt in positive if not crt]
print("outside proved CRT list: (row necklaces, star, A3); total", len(outside))
for entry in outside[:100]:
    print(entry)
```
