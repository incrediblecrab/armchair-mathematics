```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb

edges = list(combinations(range(4), 2))
graphic = {sum(1 << i for i,(u,v) in enumerate(edges) if p[u] == p[v]):
           4 - len(set(p)) for p in product(range(4), repeat=4)}
uniform = {0:0, 1:1, 2:1, 4:1, 8:1, 15:2}
rank = {k | u << 6 | v << 10: r+s+v.bit_count()
        for k,r in graphic.items() for u,s in uniform.items() for v in range(8)}
levels = [sorted(x for x in rank if rank[x] == r) for r in range(9)]
E, = levels[8]
F = levels[5]
B = levels[7] + levels[6]

# Independently compute the augmented polynomial of each lower interval
# by Prop. 4.6. For H* at the top, Prop. 4.7 cancels the last shift.
aug = {0: (1,)}
def from_subflats(x, r, strata, chow=False):
    p = [0] * (r + 1 - chow)
    for q, layer in enumerate(strata):
        sums = [0] * (q+1)
        for f in layer:
            if x & f == f:
                for j,v in enumerate(aug[f]):
                    sums[j] += v
        sign = (-1)**(r-q+1)
        for j,v in enumerate(sums):
            for d in range(r-q+1-chow):
                p[j+d] += sign*v
    return tuple(p)

for q in range(1,5):
    for x in levels[q]:
        aug[x] = from_subflats(x, q, levels[:q])
for x in F+B:
    aug[x] = from_subflats(x, 5, levels[:5])

def gamma(p):
    a = p[0]
    b = p[1]-5*a
    c = p[2]-10*a-3*b
    assert p == (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a)
    return (a,b,c)

def L(g):
    return 16*g[0]-4*g[1]+g[2]

base = gamma(from_subflats(E, 6, levels[:6], chow=True))
assert base == (200,5771,10277)
delta = []
covers = []
for x in B:
    row = [i for i,f in enumerate(F) if f & x == f]
    covers.append(sum(1 << i for i in row))
    delta.append(gamma(tuple(aug[x][j] - sum(aug[F[i]][j] for i in row)
                             for j in range(6))))
print("independent increment census:", sorted(Counter(delta).items()), flush=True)

# A two-price certificate, using the unique rank-5 flat with no coloops.
special = (1 << 10)-1
prices = [41 + 1189*(f == special) for f in F]
slacks = [sum(prices[i] for i in range(len(F)) if mask >> i & 1)-L(d)
          for mask,d in zip(covers,delta)]
assert special in F and min(slacks) >= 0
print("two-price cost, minimum slack, unrestricted upper bound:",
      sum(prices), min(slacks), L(base)+sum(prices), flush=True)

# Exact include/exclude optimization and counting, using individual flats.
n = len(B)
adj = [sum(1 << j for j,t in enumerate(covers) if not s&t) for s in covers]
@lru_cache(maxsize=160000)
def pack(mask):
    if not mask:
        return (1,), 0, 0
    bit = mask & -mask
    i = bit.bit_length()-1
    counts, value, witness = pack(mask ^ bit)
    cs, v, w = pack(mask & adj[i])
    sizes = list(counts) + [0]*max(0,len(cs)+1-len(counts))
    for k,j in enumerate(cs,1):
        sizes[k] += j
    if v + L(delta[i]) > value:
        value, witness = v + L(delta[i]), w | bit
    return tuple(sizes), value, witness

full = (1 << n)-1
counts, val, witness = pack(full)
assert counts[:4] == (1,85,1806,19579)
chosen = [i for i in range(n) if witness >> i & 1]
wg = tuple(v+sum(delta[i][j] for i in chosen) for j,v in enumerate(base))
print("all counts by size and total:", counts, sum(counts), flush=True)
print("sharp unrestricted maximum L, block masks, gamma:",
      L(base)+val, [B[i] for i in chosen], wg, flush=True)

if sum(counts) <= 10000000:
    seen = set()
    extrema = [None,None]
    mincoeff = list(base)
    def visit(mask,a,b,c):
        if (a,b,c) not in seen:
            seen.add((a,b,c))
            for j,v in enumerate((a,b,c)):
                mincoeff[j] = min(mincoeff[j],v)
            item = (b*b-4*a*c,(a,b,c))
            if extrema[0] is None or item < extrema[0]:
                extrema[0] = item
            if extrema[1] is None or item > extrema[1]:
                extrema[1] = item
        while mask:
            bit = mask & -mask
            i = bit.bit_length()-1
            mask ^= bit
            u,v,w = delta[i]
            visit(mask & adj[i],a+u,b+v,c+w)
    visit(full,*base)
    print("all distinct polynomials, discriminant extrema, coefficient minima:",
          len(seen),extrema,mincoeff)
```
