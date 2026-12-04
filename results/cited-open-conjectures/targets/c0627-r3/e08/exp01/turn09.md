```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb, gcd

# Keep the quotient-cube packing from turn 8, but choose the inner
# cube basis AFTER seeing the columns. For each requested matching
# shape, count exactly how many of the 168 ordered bases fail it.
# A sum of failure probabilities <1 certifies a COMMON working basis;
# independence of the columns is neither assumed nor needed.

@lru_cache(None)
def inner(mask):
    if not mask:
        return frozenset({(0,0,0)})
    i = (mask & -mask).bit_length()-1
    rest = mask ^ (1 << i)
    out = set(inner(rest))
    for j in range(3):
        y = 1 << (i ^ (1 << j))
        if rest & y:
            for a in inner(rest ^ y):
                b = list(a)
                b[j] += 1
                if b[j] <= 3:
                    out.add(tuple(b))
    return frozenset(out)

maps = []
for a,b,c in permutations(range(1,8),3):
    if c == a ^ b:
        continue
    maps.append(tuple((a if x&1 else 0) ^ (b if x&2 else 0) ^
                      (c if x&4 else 0) for x in range(8)))
assert len(maps) == 168

shapes = list(product(range(4), repeat=3))
fail = [{s:0 for s in shapes} for k in range(9)]
seen = set()
for mask in range(256):
    if mask in seen:
        continue
    counts = Counter()
    pts = [x for x in range(8) if mask >> x & 1]
    for g in maps:
        xs = [g[x] for x in pts]
        counts.update(inner(sum(1 << x for x in xs)))
        for v in range(8):
            seen.add(sum(1 << (x^v) for x in xs))
    for s in shapes:
        fail[len(pts)][s] = max(fail[len(pts)][s], 168-counts[s])
assert len(seen) == 256

# Cost zero means every basis works. Otherwise a charge of j units
# means strictly fewer than j/8 of the bases fail. Total charge <=8
# is sufficient, including the case of one highly constrained column.
K = 8
def idx(s):
    return s[0]+4*s[1]+16*s[2]
valid = {s:sum(1 << idx(b) for b in shapes if all(x+y <= 3 for x,y in zip(s,b)))
         for s in shapes}
ops = []
ids = {}
for k in range(9):
    for r in (0,3,6):
        if r > k:
            continue
        choices = []
        for s in shapes:
            f = fail[k][s]
            if 2*sum(s) <= k-r and f < 168 and sum(s):
                choices.append((idx(s),valid[s],1+K*f//168 if f else 0))
        choices = tuple(choices)
        if choices not in ops:
            ops.append(choices)
        ids[k,r] = ops.index(choices)

@lru_cache(None)
def lower(p):
    if not p:
        return (1,)*(K+1)
    prev = lower(p[:-1])
    out = list(prev)
    for shift, ok, charge in ops[p[-1]]:
        for j in range(charge,K+1):
            out[j] |= (prev[j-charge] & ok) << shift
    return tuple(out)

# Three independent quotient edges; at each end reserve three sites.
# Among 3x3 crossings two have identical difference; their endpoints
# are disjoint, and the two remaining sites supply an ordinary pair.
edges = list(combinations(range(8),2))
degree = set()
for es in combinations(edges,3):
    a,b,c = (x^y for x,y in es)
    if a==b or c in (a,b,a^b):
        continue
    ds = tuple(sum(i in e for e in es) for i in range(8))
    if max(ds) <= 2:
        degree.add(ds)
geom = [(0,1,2)+p for p in permutations(range(3,8))
        if next(x for x in p if x != 3)==4]
covers = {}
for i,g in enumerate(geom):
    for ds in degree:
        cost = tuple(3*ds[x] for x in g)
        covers[cost] = covers.get(cost,0) | (1 << i)
every = (1 << len(geom))-1
costs = sorted(covers,key=lambda a:-covers[a].bit_count())

def covered(p):
    ans = 0
    for a in costs:
        if not covers[a] & ~ans or any(x<y for x,y in zip(p,a)):
            continue
        key = tuple(sorted(ids[x,y] for x,y in zip(p,a)))
        if lower(key)[K] >> 63:
            ans |= covers[a]
            if ans == every:
                break
    return ans

def hull(points):
    ps = sorted(set(points))
    if len(ps)<2:
        return ps
    def side(seq):
        s = []
        for p in seq:
            while len(s)>=2:
                x,y = s[-2:]
                if (y[0]-x[0])*(p[1]-x[1]) > (y[1]-x[1])*(p[0]-x[0]):
                    break
                s.pop()
            s.append(p)
        return s
    return side(ps)[:-1]+side(ps[::-1])[:-1]

profiles = list(combinations_with_replacement(range(9),8))
print("worst failed bases out of 168 by column size 4..8:",
      {s:[fail[k][s] for k in range(4,9)] for s in
       [(1,0,0),(2,0,0),(1,1,0),(1,1,1),(3,0,0)]},flush=True)
for n in range(42,35,-1):
    ps = [p for p in profiles if sum(p)==n]
    bad = []
    for p in ps:
        missing = (every ^ covered(p)).bit_count()
        if missing:
            bad.append((sum(comb(k,2) for k in p),sum(comb(k,3) for k in p),
                        p,missing))
    if not bad:
        print(n,"sites: ALL",len(ps),"profiles pack in every geometry",flush=True)
        continue
    poly = hull([(x,y) for x,y,_,_ in bad])
    normals = {(1,0),(-1,0),(0,1),(0,-1)}
    for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
        a,b = y-v,u-x
        h = gcd(a,b)
        if h:
            normals.update(((a//h,b//h),(-a//h,-b//h)))
    sep = []
    for a,b in normals:
        lo = min(a*x+b*y for x,y in poly)
        expected = 31*a*comb(n,2)+3*b*comb(n,3)
        if 279*lo > expected:
            sep.append((abs(a)+abs(b),a,b,lo,expected))
    print(n,"sites:",len(ps),"profiles;",len(bad),"with unresolved geometries;",
          "universal separator (norm,a,b,min_bad,279*mean)",min(sep) if sep else None,
          "first unresolved",min(bad),flush=True)
```
