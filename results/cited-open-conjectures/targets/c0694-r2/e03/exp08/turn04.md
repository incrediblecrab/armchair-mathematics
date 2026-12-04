```python
from collections import Counter
from itertools import accumulate, permutations, product, combinations
from math import factorial, prod

mu = (7, 6, 6, 6, 6, 3, 2)
def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for t in partitions(n-i, i):
            yield (i,) + t

pref = tuple(accumulate(mu))
spectrum = Counter()
for lam in partitions(36, 36):
    if len(lam) <= len(mu) and all(x >= y for x,y in zip(accumulate(lam),pref)):
        spectrum[sum(a*(a-1)//2-i*a for i,a in enumerate(lam))] += 1
N = prod(factorial(i) for i in mu[:-1])
print("Young quotient:", mu, "constituent shapes:", sum(spectrum.values()),
      "lowest contents with counts:", sorted(spectrum.items())[:6],
      "zero contents:", spectrum[0])
print("ordinary messages per orbit:", N, "forced centers per orbit:", N//630)
assert spectrum[0] == 0 and N % 630 == 0

# For (u,v) from {7,8,9}, put the other 24 ordinary labels first in
# four contiguous 6-blocks. In the last ten ordinary positions put
# {1,...,6,u,v,33,34}. Three contiguous positions hold {u,33,34};
# the seven other positions hold {1,...,6,v}. After deleting the two
# pads, u is fixed at zero-based position k in the remaining eight.
def digits(w):
    return {x: sum(y<x for y in w[i+1:]) for i,x in enumerate(w)}

S = (1,2,3,4,5,6)
pairs = list(combinations((7,8,9),2))
for u,v in pairs:
    for k in (0,6,7):
        counts = Counter()
        pads = {}
        for msg in permutations(S+(v,)):
            compressed = msg[:k]+(u,)+msg[k:]
            d = digits(compressed)
            small = digits(tuple(x for x in msg if x in S))
            assert all(d[x]==small[x] for x in S)
            counts[d[u],d[v]] += 1
            for pad in permutations((u,33,34)):
                full = msg[:k]+pad+msg[k:]
                f = digits(full)
                assert all(f[x]==d[x] for x in compressed)
                dd = f[33],f[34]
                assert pads.setdefault(pad,dd)==dd
        assert set(counts.values())=={720} and len(pads)==6
        if u==7 and v==8:
            print("compressed u-position",k,"(u-digit,v-digit) each 720 times:",
                  sorted(counts))

# At a primitive seventh root, the four outer factors, the pad factor,
# and the small-label factor cannot vanish: their term counts are 720
# or 6. The displayed seven-term sum must therefore be rainbow mod 7.
# k=0 and 7 force v[0:7] and v[1:8] both rainbow, with v[0]=v[7]=0.
# Check every such normalized v-row and every possible A_u(1) at k=6.
allowed = set()
valid_rows = 0
for mid in permutations(range(1,7)):
    vrow = (0,)+mid+(0,)
    for a in range(7):
        exponents = [0]+[(a+vrow[r])%7 for r in range(2,8)]
        if len(set(exponents))==7:
            valid_rows += 1
            allowed.add((a,vrow[1]))
triples = [x for x in product(range(7),repeat=3)
           if all((x[i],x[j]) in allowed for i,j in combinations(range(3),2))]
print("valid (A_u(1),v-row) cases:",valid_rows,
      "allowed (A_u(1),A_v(1)) mod 7:",sorted(allowed))
print("joint possibilities for (A_7(1),A_8(1),A_9(1)):",triples)
assert not triples
```
