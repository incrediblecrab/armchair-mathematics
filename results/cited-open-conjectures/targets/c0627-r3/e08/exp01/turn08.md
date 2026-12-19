```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from math import comb, gcd

# Strengthen the previous slicing test: reserve CAPACITY for the top
# crossings, not particular endpoints. Pick the inner pairs first from
# the entire original column. A 6-site column with a 3-site reservation
# still guarantees an edge in ANY prescribed cube direction; a bare
# 3-site column does not.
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

local = [frozenset.intersection(*(inner(mask) for mask in range(256)
                                   if mask.bit_count() == k)) for k in range(9)]
def idx(a):
    return a[0]+4*a[1]+16*a[2]

actionsets = []
actionid = {}
ops = []
for k in range(9):
    for r in (0,3,6):
        if r > k:
            continue
        a = frozenset(x for x in local[k] if 2*sum(x) <= k-r)
        if a not in actionsets:
            actionsets.append(a)
            ops.append(tuple((idx(x),sum(1 << idx(b) for b in product(range(4),repeat=3)
                                         if all(i+j <= 3 for i,j in zip(x,b))))
                             for x in a))
        actionid[k,r] = actionsets.index(a)

@lru_cache(None)
def lower(p):
    if not p:
        return 1
    prev = lower(p[:-1])
    out = 0
    for delta, valid in ops[p[-1]]:
        out |= (prev & valid) << delta
    return out

edges = list(combinations(range(8),2))
degree = set()
for es in combinations(edges,3):
    a,b,c = (x ^ y for x,y in es)
    if a == b or c in (a,b,a ^ b):
        continue
    ds = tuple(sum(i in e for e in es) for i in range(8))
    if max(ds) <= 2:
        degree.add(ds)
geom = [(0,1,2)+p for p in permutations(range(3,8))
        if next(x for x in p if x != 3) == 4]
every = (1 << len(geom))-1
covers = {}
for i,g in enumerate(geom):
    for ds in degree:
        cost = tuple(3*ds[x] for x in g)
        covers[cost] = covers.get(cost,0) | (1 << i)
costs = sorted(covers, key=lambda a: -covers[a].bit_count())

def covered(p):
    ans = 0
    for a in costs:
        if not covers[a] & ~ans or any(x<y for x,y in zip(p,a)):
            continue
        if lower(tuple(sorted(actionid[x,y] for x,y in zip(p,a)))) >> 63:
            ans |= covers[a]
            if ans == every:
                break
    return ans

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
for n in range(46,35,-1):
    ps = [p for p in profiles if sum(p)==n]
    bad = []
    for p in ps:
        m = covered(p)
        if m != every:
            P = sum(comb(k,2) for k in p)
            Q = sum(comb(k,3) for k in p)
            bad.append((P,Q,p,30-m.bit_count()))
    if not bad:
        print(n,"all",len(ps),"column profiles pack for every slicing",flush=True)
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
        expected = 31*a*comb(n,2)+3*b*comb(n,3)
        if 279*lo > expected:
            sep.append((abs(a)+abs(b),a,b,lo,expected))
    print("sites",n,"profiles",len(ps),"with bad geometries",len(bad),
          "min-pair bad",min(bad),
          "universal separator (norm,a,b,min_bad,279*mean)",min(sep) if sep else None,
          "bad profiles at/below mean pair moment",
          [(p,g) for P,Q,p,g in bad if 9*P <= comb(n,2)][:5],flush=True)
```
