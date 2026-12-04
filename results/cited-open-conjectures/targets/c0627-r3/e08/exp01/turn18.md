```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb

# Test the ORIGINAL packing below the 42-distinct-site threshold.
# For n=40,41, put all three preliminary gadgets in the majority of
# a thinnest cut, if its minority has <=14 sites. The majority still
# has >=18 sites before the last gadget, so EVERY direction in its
# 5-space then has >=2 disjoint edges. The protected minority loses
# nothing. Every other minority has >=11 sites (two cuts of size <=10
# would put >=n-20>16 sites in their majority intersection).
#
# Demand that each other cut of minority 11..14 be crossed by at least
# one preliminary direction. Parseval bounds how many there are. Their
# restrictions to the protected 5-space are nonzero. A crossed cut
# loses at most ten sites on each side and does not descend to the
# 3-dimensional quotient. Uncrossed quotient cuts retain >=3 per side.
for n in (40,41):
    budget = n*(64-n)
    max_other = budget//(n-28)**2 - 1
    total = 31*30*28
    excluded = max_other * (15*14*12)
    assert total > excluded and n-14-8-16 >= 2
    # If all cuts have minimum >=15, no protection is needed. After
    # two gadgets there are >=32 sites, forcing a repeated difference
    # outside their 2-space, even if a prescribed third direction fails.
    A = n-8
    q,r = divmod(A,4)
    cross = comb(A,2)-q*6-comb(r,2)
    assert cross > 60
    print("sites",n,"protected-cut independent triples guaranteed",
          total-excluded,"of",total,"unprotected third-step margin",cross-60)

# After removing those 12 sites, ask whether the 28- or 29-site
# analogue of the 30-site quotient lemma holds. Reserve an affine
# frame. Force three further parallel gadgets independent modulo the
# preliminary 3-space. At least 16 sites, including the frame, would
# then remain for the six ordinary pairs.
def enlarge(span,v):
    return span | sum(1 << (x^v) for x in range(8) if span >> x & 1)

edges = {v: [(x,x^v) for x in range(8) if x < (x^v)] for v in range(1,8)}

@lru_cache(maxsize=180000)
def win(p,span):
    for v,E in edges.items():
        if span >> v & 1:
            continue
        E = [(p[x]*p[y],x,y) for x,y in E if p[x]*p[y]]
        if sum(z[0] for z in E) <= 8:
            continue
        new = enlarge(span,v)
        if new == 255:
            return True
        E.sort(reverse=True)
        for k in range(1,len(E)+1):
            for A in combinations(E,k):
                if sum(z[0] for z in A) <= 8:
                    continue
                ok = True
                for (_,x,y),(_,z,w) in combinations_with_replacement(A,2):
                    if x==z and min(p[x],p[y])<2:
                        continue
                    q = list(p)
                    for i in (x,y,z,w):
                        q[i] -= 1
                    if not win(tuple(q),new):
                        ok = False
                        break
                if ok:
                    return True
    return False

def frame(p,order):
    cols = [i for i in order if p[i]]
    def rec(j,h,span,q):
        if j==len(cols):
            return win(tuple(q),1)
        x = cols[j]
        sp = enlarge(span,x^cols[0])
        inc = int(j==0 or sp!=span)
        k = p[x]
        for hh in range(max(h,(k-1).bit_length()),min(3,h+k-inc)+1):
            q[x] = k-inc-hh+h
            if not rec(j+1,hh,sp,q):
                q[x] = k
                return False
        q[x] = k
        return True
    return rec(0,0,1,list(p))

geom = [(0,1,2)+a for a in permutations(range(3,8))
        if next(x for x in a if x!=3)==4]
cuts = [tuple(x for x in range(8) if (x&v).bit_count()%2) for v in range(1,8)]
assert len(geom)==30
for n in (29,28):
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
            a = min(min(b,n-b) for C in cuts for b in [sum(p[x] for x in C)])
            if a<3:
                stats["thin"] += 1
            elif any(frame(p,g[i:]+g[:i]) for i in range(8)):
                stats["certified"] += 1
            else:
                failures.append((a,p))
    print("residual",n,"tables",dict(stats),"unresolved",len(failures),
          "unresolved by minimum cut",sorted(Counter(a for a,p in failures).items()),
          "first five",failures[:5],flush=True)
    if not failures:
        print("Every",n+12,"distinct parity sites have the original packing, for all lifts.")
```
