```python
from itertools import combinations
from math import comb, gcd

# Independent coverage audit: count affine orbits by Burnside at each weight.
# Columns: cyclic (basis,s1,s2), noncyclic (s1,s2).
counts = {
    4: (0,0,0,38,0), 5: (185,0,0,2,0), 6: (797,0,0,14,0),
    7: (0,0,0,2846,0), 8: (0,0,8528,0,0), 9: (0,21731,0,0,0),
    10: (47772,29,0,0,0), 11: (91122,0,0,26,0),
    12: (0,0,0,0,151924), 13: (0,0,221959,0,0),
    14: (0,285357,0,0,0), 15: (323271,125,0,0,0),
    16: (323271,0,0,125,0), 17: (0,0,0,0,285357),
    18: (0,0,221959,0,0), 19: (0,151924,0,0,0),
    20: (91122,26,0,0,0), 21: (47772,0,0,29,0)
}
for b, row in counts.items():
    fixed = comb(31, b)  # Identity; pure nonidentity translations fix no b-set.
    for d in (2, 3, 5, 6, 10, 15, 30):
        phi = sum(gcd(j, d) == 1 for j in range(1, d+1))
        fixed += 31 * phi * sum(comb(30//d, r//d) for r in (b, b-1) if r%d == 0)
    assert fixed == 930 * sum(row), (b, fixed, row)
totals = tuple(map(sum, zip(*counts.values())))
print("Burnside counts match every b=4..21. Certificate totals:", totals, "sum:", sum(totals))

# Direct audit of three example certificates. Enumerate actual 31-bit words,
# restrict each to every translate, and count cliques by unordered tuples.
U = 2**31 - 1
def audit(B, s, rows):
    b = B.bit_count()
    words = [0]
    for r in rows:
        words += [x ^ r for x in words]
    assert len(set(words)) == len(words) == 1 << (b+s)
    D = set()
    for t in range(31):
        window = ((B << t) & U) | (B >> (31-t))
        K = [x for x in words if not (x & window)]
        assert len(K) == 1 << s
        D.update(K)
    D.remove(0)
    V = sorted(D)
    def is_clique(vertices):
        return all((x ^ y) in D for x, y in combinations(vertices, 2))
    clique_counts = [sum(is_clique(c) for c in combinations(V, r)) for r in range(2, 2**s+1)]
    assert clique_counts[-1] == 0
    print("B =", [i for i in range(31) if B>>i & 1], "s =", s,
          "rank =", len(rows), "all 31 window ranks =", b, "|D| =", len(D),
          "clique counts (size 2 upward) =", clique_counts, "optimum =", 1 << (31-b))

cols = [4,23,28,27,31,4,2,8,6,2,28,18,25,3,12,27,30,20,3,29,22,12,9,10,21,22,1,6,10,26,5]
audit(2097233, 1, [sum(((v>>i)&1)<<j for j,v in enumerate(cols)) for i in range(5)])
audit(2099697, 2, [2335089 << i for i in range(10)])

# Noncyclic parity section of a cyclic parent, constructed before restriction.
g, h = 65815, 1108798492
parent = [g << i for i in range(15)]
odd = lambda x: (x & h).bit_count() % 2
p = next(r for r in parent if odd(r))
audit(2162148, 2, [r ^ (p if odd(r) else 0) for r in parent if r != p])
```
