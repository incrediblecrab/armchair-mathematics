```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb

# Can 38 or 39 distinct sites already force the ORIGINAL packing?
# First check that ANY prescribed independent triple of preliminary
# directions supports two disjoint edges per direction. Slice by their
# span. In each eight-point column use only actions guaranteed for every
# subset of that size; capacities count actual endpoints, not just edges.
@lru_cache(None)
def inner(mask):
    if not mask:
        return frozenset({(0,0,0)})
    i = (mask & -mask).bit_length()-1
    rest = mask ^ (1 << i)
    out = set(inner(rest))
    for j in range(3):
        other = 1 << (i ^ (1 << j))
        if other & rest:
            for a in inner(rest ^ other):
                b = list(a)
                b[j] += 1
                if b[j] <= 2:
                    out.add(tuple(b))
    return frozenset(out)

local = [frozenset.intersection(*(inner(x) for x in range(256)
                                   if x.bit_count() == k)) for k in range(9)]

@lru_cache(None)
def demands(p):
    if not p:
        return {(0,0,0)}
    return {tuple(x+y for x,y in zip(a,b))
            for a in demands(p[:-1]) for b in local[p[-1]]
            if all(x+y <= 2 for x,y in zip(a,b))}

for n in (38,39):
    ps = [p for p in combinations_with_replacement(range(9),8) if sum(p)==n]
    bad = [p for p in ps if (2,2,2) not in demands(p)]
    print("sites",n,"prescribed preliminary triple: profiles",len(ps),
          "unresolved",len(bad),"first",bad[:2],flush=True)
    assert not bad

    # If all cuts have minority >=11, cross every cut of size <=14.
    # Parseval bounds their number. Two distinct forbidden families
    # (triples contained in the respective hyperplanes) overlap in
    # exactly 15*14*12 ordered independent triples.
    budget = n*(64-n)
    bound = budget//(n-28)**2
    remaining = 63*62*60 - bound*31*30*28 + 15*14*12
    assert bound >= 2 and remaining > 0

    # Otherwise protect a thinnest cut by placing all three gadgets in
    # its majority. Other minorities have size >= n-16-a >= 12.
    # Cross every other cut of size <=14. This is possible even with
    # directions confined to the protected hyperplane.
    thin = []
    for a in range(n-32,11):
        other = (budget-(n-2*a)**2)//(n-28)**2
        allowed = 31*30*28 - other*15*14*12
        assert n-16-a >= 12 and n-a-8-16 >= 2 and allowed > 0
        thin.append(allowed)
    print("minimum good direction triples: no protected cut",remaining,
          "protected cut",min(thin),flush=True)

# After removing the 12 preliminary endpoints, every cut still has a
# nonempty minority: a crossed cut loses at most ten from either side.
# Moreover every cut descending to the quotient has >=3 on either side.
# Test the 26/27-site quotient lemma. Besides protecting a full frame,
# allow a partially reserved frame: once its direction space contains
# the whole inner 3-space, only the quotient span must survive.
def extend(sp,v):
    return sp | sum(1 << (u^v) for u in range(8) if sp >> u & 1)

cuts = [sum(1 << x for x in range(8) if (x&v).bit_count()%2) for v in range(1,8)]
spanning = [all(mask&C and mask&(255^C) for C in cuts) for mask in range(256)]
edges = {v: [(x,x^v) for x in range(8) if x < (x^v)] for v in range(1,8)}

@lru_cache(maxsize=180000)
def win(p,sp,keep):
    if sp == 255:
        return keep == 255 or spanning[keep | sum(1 << i for i,k in enumerate(p) if k)]
    for v,E in edges.items():
        if sp >> v & 1:
            continue
        active = sorted(((p[x]*p[y],x,y) for x,y in E if p[x]*p[y]),reverse=True)
        if sum(z[0] for z in active) <= 8:
            continue
        new = extend(sp,v)
        if new == keep == 255:
            return True
        for k in range(1,len(active)+1):
            for A in combinations(active,k):
                if sum(z[0] for z in A) <= 8:
                    continue
                good = True
                # Every collision of actual differences uses one of
                # these footprints. Require success whichever occurs.
                for (_,x,y),(_,z,w) in combinations_with_replacement(A,2):
                    if x==z and min(p[x],p[y])<2:
                        continue
                    q = list(p)
                    for i in (x,y,z,w):
                        q[i] -= 1
                    if not win(tuple(q),new,keep):
                        good = False
                        break
                if good:
                    return True
    return False

def certify(p,order,partial):
    cols = [i for i in order if p[i]]
    def rec(j,h,sp,q,keep):
        if j == len(cols):
            # The input is known to span affinely, so a final kernel
            # dimension <3 cannot be the actual frame-charge branch.
            return h < 3 or win(tuple(q),1,255)
        if partial and h==3 and win(tuple(q),1,255 if spanning[keep] else keep):
            return True
        x = cols[j]
        new = extend(sp,x^cols[0])
        inc = int(j==0 or new!=sp)
        k = p[x]
        for hh in range(max(h,(k-1).bit_length()),min(3,h+k-inc)+1):
            charge = inc+hh-h
            q[x] = k-charge
            if not rec(j+1,hh,new,q,keep | ((1 << x) if charge else 0)):
                q[x] = k
                return False
        q[x] = k
        return True
    return rec(0,0,1,list(p),0)

geom = [(0,1,2)+a for a in permutations(range(3,8))
        if next(x for x in a if x!=3)==4]
assert len(geom)==30
for n in (27,26):
    stats = Counter()
    failures = []
    for asc in combinations_with_replacement(range(9),8):
        if sum(asc)!=n:
            continue
        seen = set()
        for g in geom:
            pp = [0]*8
            for x,k in zip(g,reversed(asc)):
                pp[x] = k
            p = tuple(pp)
            if p in seen:
                continue
            seen.add(p)
            a = min(min(b,n-b) for C in cuts for b in
                    [sum(p[i] for i in range(8) if C >> i & 1)])
            if a<3:
                stats["thin"] += 1
                continue
            orders = [g[i:]+g[:i] for i in range(8)]
            if any(certify(p,o,False) for o in orders):
                stats["full frame"] += 1
            elif any(certify(p,o,True) for o in orders):
                stats["partial frame"] += 1
            else:
                failures.append((a,p))
    print("residual",n,"tables",dict(stats),"unresolved",len(failures),
          "by minimum cut",sorted(Counter(a for a,p in failures).items()),
          "first five",failures[:5],flush=True)
    if not failures:
        assert n-12 >= 13
        print("Every",n+12,"distinct parity sites pack: six independent "
              "parallel gadgets leave a spanning ordinary pool of",n-12,flush=True)

# A bound of 36 distinct endpoints alone would be false: all 36
# would be used. The double directions cancel in the total XOR,
# whereas the six ordinary basis directions have nonzero XOR.
from functools import reduce
from operator import xor
print("36-site packing obstruction: sites 0..35, XOR",reduce(xor,range(36)),
      "(an endpoint obstruction, not a 46-term counterexample).")
```
