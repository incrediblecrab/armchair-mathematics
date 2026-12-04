```python
from collections import Counter
from itertools import product
from math import comb, prod

# Classify all capacity quadruples for every k by their residues modulo 27.
# If the residue sum is 27*d, there are k-d disjoint identical-term 27-blocks.
deficits = Counter()
for a, b, c in product(range(27), repeat=3):
    z = (-a-b-c) % 27
    deficits[(a+b+c+z)//27] += 1
print("capacity residue classes by initial deficit:", sorted(deficits.items()))

# Invariant: disjoint reserved zero sums have total 27*(k-d), and their
# unions realize every multiplier from 0 to k-d. For d>0 the unreserved
# length is (k+d)*27-1, enough for Lemma 2.1 at length (k+1)*27-1.
# Its extracted multiplier j lies in [1,k]. For j>=d, reserve k-j
# from the old blocks and finish. Only j<d gives a nonterminal transition.
depth = {0: 0}
for d in range(1, max(deficits)+1):
    successors = []
    for j in range(1, d):
        # The old interval and its translate by j overlap or touch even at
        # the smallest permitted k=5, hence also for every larger k.
        assert j <= 5-d+1
        successors.append((j, d-j))
    depth[d] = 1 + max((depth[v] for _, v in successors), default=0)
    print("deficit", d, "nonterminal (j,new deficit)", successors,
          "terminal j in [%d,k]" % d, "max extractions", depth[d])

# Independent pilot count: enumerate actual added multiplicities, not
# packets. Force the flat count by LENGTH and then test the last coordinate.
B = (26,26,34,49)
rows3 = [(1,0,1,1),(1,1,0,2),(2,1,1,0)] * 2
rows9 = [(3,1,4,0),(6,2,1,5),(0,1,3,7),(3,4,0,2)] * 3
basis = {}
for t in product(range(3),range(9),range(9),range(9)):
    xs = [(-sum(v*w for v,w in zip(row,t)))%3 for row in rows3]
    ys = [(-sum(v*w for v,w in zip(row,t)))%9 for row in rows9]
    ways = prod(comb(2,x) for x in xs)*prod(comb(8,y) for y in ys)
    basis[t] = sum(xs), sum(ys), ways

binoms = [[comb(b,a) for a in range(b+1)] for b in B]
flat = [comb(26,c) for c in range(27)]
vectors = indexed = 0
for a,b,z,w in product(*(range(v+1) for v in B)):
    X,Y,ways = basis[a%3,b%9,z%9,w%9]
    c = 135-X-Y-a-b-z-w
    if 0 <= c <= 26 and (9*X+3*Y+c+9*a+3*b+z+w)%27 == 0:
        vectors += 1
        indexed += ways*flat[c]*prod(tab[t] for tab,t in zip(binoms,(a,b,z,w)))
print("direct multiplicity check (examined, zero-sum vectors, indexed N_135):",
      prod(v+1 for v in B), vectors, indexed)
```
