```python
from collections import Counter
from itertools import combinations

# Give the b=15 relaxed flag a short upper certificate directly in terms of
# intersections, so its reported size does not depend on a clique solver.
def rot(x, h, n):
    return ((x << h) | (x >> (n-h))) & ((1 << n)-1)

rows = (31, 15, 16, 31, 0, 0, 0)
B = [x for x in range(35) if rows[x % 7] >> (x % 5) & 1]
cols = [sum(1 << (x % 7) for x in B if x % 5 == h) for h in range(5)]
assert cols == [11,11,11,11,13]

# In EACH of the five column projections, pairwise intersections must contain
# a member of W. Thus two column holes must have union inside one block in C.
W = {rot(w,u,7) for w in cols for u in range(7)}
C = {127 ^ w for w in W}
assert len(C) == 14 and all(c.bit_count() == 4 for c in C)
compatible = [any(s & c == s for c in C) for s in range(128)]

# A column family containing a four-point hole is inside its 16-member star.
# For a three-point hole T, every hole is in one of at most two stars.
# In the two-star case, pair each hole exclusive to the first star with an
# incompatible hole exclusive to the second; the common holes are unrestricted.
triple_hist = Counter()
for T in range(128):
    if T.bit_count() != 3:
        continue
    blocks = [c for c in C if T & c == T]
    triple_hist[len(blocks)] += 1
    assert 1 <= len(blocks) <= 2
    if len(blocks) == 2:
        c,d = blocks
        assert c & d == T
        X = [s for s in range(128) if s & T == s]
        pairs = [(s | (c ^ T), (T ^ s) | (d ^ T)) for s in X]
        assert len({x for x,y in pairs} | {y for x,y in pairs}) == 16
        assert all(not compatible[x | y] for x,y in pairs)
        assert len(X) + len(pairs) == 16

# If every hole has size at most two, group pair holes by their midpoint.
# Any two distinct pairs with the same midpoint have incompatible union.
groups = [[(1 << ((j-i) % 7)) | (1 << ((j+i) % 7)) for i in (1,2,3)]
          for j in range(7)]
assert len(set(sum(groups, []))) == 21
assert all(not compatible[x | y] for g in groups for x,y in combinations(g,2))
assert 1 + 7 + len(groups) == 15
print("B in Z/35:", B)
print("columns:", cols, "allowable four-point blocks:", sorted(C))
print("three-point holes by number of covering blocks:", sorted(triple_hist.items()))
print("seven incompatible midpoint triples of pair-hole masks:", groups)
print("column upper bounds by largest hole: <=2: 15; 3: 16; 4: 16.")
print("Five projections determine each member; upper =", 16**5,
      "fixed-B star =", 2**(35-len(B)), "density = 1/", 2**len(B), sep="")
```
