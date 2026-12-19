```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from math import comb, gcd

# Dense parity supports: certify a 36-endpoint packing using only distinct
# sites. Slice F2^6 by a 3-space W into eight columns, each an affine cube.
# For the three quotient directions, use three edges of independent XOR
# in the quotient cube. Allocate three sites at EACH end of EACH edge.
# Nine crossings have only eight lifts of the quotient direction, so two
# are parallel (and disjoint). The last two endpoints make an ordinary
# pair. Thus each edge supplies one double switch and one ordinary pair.
#
# Within W, allocate three parallel pairs in each of three fixed basis
# directions, spread across columns. Put these aside FIRST, so the top
# allocations only need to meet their column capacities.

def submask(v):
    while True:
        yield v
        if not v:
            break
        v = (v-1) & original  # unused; local matching recursion below

@lru_cache(None)
def inner(mask):
    if not mask:
        return frozenset({(0,0,0)})
    i = (mask & -mask).bit_length()-1
    rest = mask ^ (1 << i)
    ans = set(inner(rest))
    for j in range(3):
        y = 1 << (i ^ (1 << j))
        if rest & y:
            for a in inner(rest ^ y):
                b = list(a)
                b[j] += 1
                if b[j] <= 3:
                    ans.add(tuple(b))
    return frozenset(ans)

local = []
for k in range(9):
    sets = [inner(mask) for mask in range(256) if mask.bit_count() == k]
    local.append(sorted(frozenset.intersection(*sets)))

# A 64-bit bitset indexes the attainable demand triples in {0,1,2,3}^3.
def idx(a):
    return a[0] + 4*a[1] + 16*a[2]

trans = []
for actions in local:
    ops = []
    for a in actions:
        valid = sum(1 << idx(b) for b in product(range(4), repeat=3)
                    if all(x+y <= 3 for x,y in zip(a,b)))
        ops.append((idx(a), valid))
    trans.append(ops)

@lru_cache(None)
def lower(p):
    if not p:
        return 1
    prev = lower(p[:-1])
    out = 0
    for delta, valid in trans[p[-1]]:
        out |= (prev & valid) << delta
    return out

edges = list(combinations(range(8),2))
degree = set()
for es in combinations(edges,3):
    a,b,c = (x ^ y for x,y in es)
    if a == b or c in (a,b,a ^ b):
        continue
    deg = [0]*8
    for x,y in es:
        deg[x] += 1
        deg[y] += 1
    if max(deg) <= 2:
        degree.add(tuple(deg))

# The eight slots are sorted by occupancy. Up to AGL(3,2) send the
# first three slot labels to 0,1,2 and the first label outside their
# affine plane to 4. This leaves 30 geometries, including harmless
# duplicates when column sizes tie.
geom = [(0,1,2)+p for p in permutations(range(3,8))
        if next(x for x in p if x != 3) == 4]
assert len(geom) == 30
every = (1 << len(geom))-1
covers = {}
for i,g in enumerate(geom):
    for v in degree:
        cost = tuple(3*v[x] for x in g)
        covers[cost] = covers.get(cost,0) | (1 << i)
costs = sorted(covers, key=lambda a: -covers[a].bit_count())

def covered(p):
    ans = 0
    for a in costs:
        if not (covers[a] & ~ans):
            continue
        r = tuple(x-y for x,y in zip(p,a))
        if min(r) >= 0 and lower(tuple(sorted(r))) >> 63:
            ans |= covers[a]
            if ans == every:
                break
    return ans

# For a uniformly chosen W, any two distinct sites share a column
# with probability 1/9; any three share one with probability 1/93.
# Use these exact moment identities to force a good slicing, if the
# expected pair/triple point is outside the convex hull of bad profiles.
def hull(points):
    ps = sorted(set(points))
    if len(ps) < 2:
        return ps
    def side(seq):
        s = []
        for p in seq:
            while len(s) >= 2:
                x,y = s[-2:]
                if (y[0]-x[0])*(p[1]-x[1]) > (y[1]-x[1])*(p[0]-x[0]):
                    break
                s.pop()
            s.append(p)
        return s
    return side(ps)[:-1] + side(ps[::-1])[:-1]

profiles = list(combinations_with_replacement(range(9),8))
print("inner universal options by column size", [len(a) for a in local],
      "top degree patterns",len(costs), flush=True)
for n in (46,45,44,43,42,40,38,36):
    ps = [p for p in profiles if sum(p) == n]
    bad = []
    weak = 0
    for p in ps:
        m = covered(p)
        if m != every:
            P = sum(comb(k,2) for k in p)
            Q = sum(comb(k,3) for k in p)
            bad.append((P,Q,p,30-m.bit_count()))
            weak += 9*P <= comb(n,2)
    if not bad:
        print(n,"all",len(ps),"profiles certified for every slicing",flush=True)
        continue
    poly = hull([(P,Q) for P,Q,_,_ in bad])
    normals = {(1,0),(-1,0),(0,1),(0,-1)}
    for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
        a,b = y-v,u-x
        h = gcd(a,b)
        if h:
            normals.update(((a//h,b//h),(-a//h,-b//h)))
    sep = []
    for a,b in normals:
        lo = min(a*P+b*Q for P,Q in poly)
        expected279 = 31*a*comb(n,2) + 3*b*comb(n,3)
        if 279*lo > expected279:
            sep.append((abs(a)+abs(b),a,b,lo,expected279))
    print("sites",n,"sorted profiles",len(ps),"partially unresolved",len(bad),
          "unresolved at/below mean pair moment",weak,
          "minimum-P unresolved profile",min(bad),
          "universal separator (norm,a,b,min_bad,279*mean)",
          min(sep) if sep else None,flush=True)
```
