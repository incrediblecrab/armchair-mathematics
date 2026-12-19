```python
from itertools import combinations, product
from collections import Counter
from math import comb

# Flat masks for the canonical GF(2)^5 realization (bit x = vector x).
def enlarge(U, x):
    return U | sum(1 << (y ^ x) for y in range(32) if U >> y & 1)

levels = [{1}]
for k in range(5):
    levels.append({enlarge(U, x) for U in levels[-1]
                   for x in range(1, 32) if not (U >> x & 1)})
levels = [sorted(S) for S in levels]
T = (1 << 16) - 1
def sub(A, B):
    return A & B == A

# Deletions are classified by their size and, for triples, their rank.
# Check every deletion, without assuming T or the heights are invariant.
# Rank >=3 flats must survive with the same rank for the zero-extension
# of interval witnesses from the restriction to work.
def rank_mask(A):
    U = 1
    for x in range(1, 32):
        if A >> x & 1 and not (U >> x & 1):
            U = enlarge(U, x)
    return U.bit_count().bit_length() - 1

mins = {k: min(U.bit_count() - 1 - max(V.bit_count() - 1
               for V in levels[k-1] if sub(V,U)) for U in levels[k])
        for k in range(3,6)}
assert min(mins.values()) > 3
deletions = Counter((s,rank_mask(sum(1 << x for x in X)))
                    for s in range(4) for X in combinations(range(1,32),s))
print("PG flat counts by rank:", list(map(len, levels)))
print("Minimum deletions to lower the rank of a given flat:", mins)
print("Deletion types (size,rank):", sorted(deletions.items()))

# Compute chi(-D) by successive exceptional-divisor sequences on the
# realization over GF(2), BEFORE combining terms into the proposed score.
# At a point the jth layer is O_{P^3}(-j).
# At a line through k previously blown-up points the normal bundle is
# O(1-k)^3. The jth layer has bidegree (-a+B+j(1-k),-j) on P^1 x P^2,
# where B is the sum of the point heights on that line.
def chiP(n, d):
    p = 1
    for t in range(1,n+1):
        p *= d+t
    from math import factorial
    return p // factorial(n)
def point_layers(b):
    return sum(chiP(3,-j) for j in range(1,b+1))
def line_layers(a, bs, c):
    return sum(chiP(1,-a+sum(bs)+j*(1-len(bs))) * chiP(2,-j)
               for j in range(1,c+1))
C = lambda n,k: comb(n,k) if n>=k else 0
checks = 0
for h in range(9):
    a = h+2
    assert chiP(4,-a)+point_layers(h) == C(h,3)
    for c in range(min(3,h)+1):
        for e,f in product(range(3),repeat=2):
            if e+f>2 or c+max(e,f)>h:
                continue
            bs = [h,c+e,c+f]
            actual = line_layers(a,bs,c)+sum(point_layers(b) for b in bs[1:])
            assert actual == -C(c+int(max(e,f)==2),3)
            checks += 1
assert all(line_layers(10,[6,2,4],c)==0 for c in (0,1,2))
print("Independent blowup calculation agrees for",checks,
      "admissible local (h,c,e,f) profiles; noncentral lines of height <=2 contribute zero.")
print("Central planes:",sum(sub(R,T) for R in levels[3]),
      "exterior hyperplanes per central plane:",
      sorted({sum(sub(R,H) and H!=T for H in levels[4]) for R in levels[3] if sub(R,T)}))
```
