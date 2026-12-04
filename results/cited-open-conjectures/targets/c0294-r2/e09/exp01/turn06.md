```python
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

# Stress the shared-pivot requirement with opposite neighborhoods. First
# use a planted regular host where most triples provably cannot splice.
r = 9
def arc(u, v):
    i, a = divmod(u, r)
    j, b = divmod(v, r)
    assert i != j
    return ((j-i) % 5 in (1, 2)) ^ ((a < 5) != (b < 5))

def check_cycle(c):
    assert len(set(c)) == len(c) == 15
    assert Counter(u//r for u in c) == dict.fromkeys(range(5), 3)
    assert all(arc(a,b) for a,b in zip(c,c[1:]+c[:1]))

assert all(sum(arc(u,v) for v in range(45) if v//r != u//r) == 18 for u in range(45))
counts = []
for i in range(5):
    count = 0
    outside = [v for v in range(45) if v//r != i]
    for piv in combinations(range(i*r,(i+1)*r),3):
        opp = next(((x,y) for x,y in combinations(piv,2) if (x%r<5)!=(y%r<5)),None)
        if opp:
            x,y = opp
            assert all(arc(x,v) != arc(y,v) for v in outside)
        else:
            cycle = [((i+s)%5)*r + x%r for x in piv for s in range(5)]
            check_cycle(cycle)
            for x,y in zip(piv,piv[1:]+piv[:1]):
                first,last = ((i+1)%5)*r+x%r, ((i+4)%5)*r+x%r
                assert arc(x,first) and arc(y,first) and arc(last,x) and arc(last,y)
            count += 1
    counts.append(count)
print("Planted r=9 host, exactly splicable triples by pivot class:",counts,
      "total:",sum(counts),"out of",5*comb(9,3))

# More general adversarial family: in EACH class choose three disjoint
# pairs. Between any two chosen pairs in different classes the 2x2
# orientation is a checkerboard, independently either of the two kinds.
# No hypothesis at all on other vertices or on regularity is needed.
# Split the three pairs in each nonpivot class among three disjoint boxes,
# one pair per class in each box. The next enumeration solves one box.
edges = list(combinations(range(5),2))
orders = list(permutations(range(1,5)))
by_agreement = {}
for m in range(1<<10):
    base = [[False]*5 for _ in range(5)]
    for k,(a,b) in enumerate(edges):
        base[a][b] = bool(m>>k & 1)
        base[b][a] = not base[a][b]
    # The first pivot has sign zero. Along any specified class order,
    # signs of path vertices are forced successively by the arcs.
    ends = Counter()
    for p in orders:
        sign = 0
        for a,b in zip((0,*p),p):
            sign ^= int(not base[a][b])
        if base[p[-1]][0] ^ bool(sign):
            ends[p[0],p[-1]] += 1
    for agree in range(16):
        # agree records the nonpivot pairs on which the second pivot
        # has exactly the same two arc orientations as the first.
        h = sum(k for (a,b),k in ends.items()
                if (agree>>(a-1)&1) and (agree>>(b-1)&1))
        n = agree.bit_count()
        assert h == n*(n-1)
        by_agreement[n] = h
print("Single box: 1024 base orientations x 16 second-pivot patterns;",
      "agreeing classes -> paths completed by both:",sorted(by_agreement.items()))

# Each of the three pivot pairs has a four-bit word of orientations to
# the box's positive copies. Picking the negative pivot complements its
# word. Normalize the first word to zero by renaming positive copies.
# Store, for edges 01,12,20, the eight sign choices that work. Then test
# all attainable triples of boxes, allowing any bijection from edges to
# disjoint boxes. This uses all possible checkerboards in the selected
# 30 vertices: interior orientations need not be shared between boxes.
ep = [(0,1),(1,2),(2,0)]
catalog = Counter()
for b,c in product(range(16),repeat=2):
    words = [0,b,c]
    masks = []
    for i,j in ep:
        allowed = 0
        for s in range(8):
            neg = ((s>>i) ^ (s>>j)) & 1
            disagreements = (words[i]^words[j]^(15 if neg else 0)).bit_count()
            if 4-disagreements >= 2:
                allowed |= 1<<s
        masks.append(allowed)
    catalog[tuple(masks)] += 1
outcomes = Counter()
for boxes in product(catalog,repeat=3):
    ok = 0
    for i,j,k in permutations(range(3)):
        ok |= boxes[i][0] & boxes[j][1] & boxes[k][2]
    outcomes[ok.bit_count()] += catalog[boxes[0]]*catalog[boxes[1]]*catalog[boxes[2]]
assert sum(outcomes.values()) == 256**3 and not outcomes[0]
print("Distinct box signatures:",len(catalog),
      "exact histogram {number of successful signed pivot triples: normalized configurations}:",
      sorted(outcomes.items()))
print("Checkerboard-pair family universally has a pivot splice. With m disjoint pairs per",
      "class, m>=3, guaranteed splicable triples per pivot class >=",
      min(outcomes),"* C(m,3).")
```
