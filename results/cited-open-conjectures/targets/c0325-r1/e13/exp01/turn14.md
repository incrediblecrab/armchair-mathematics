```python
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from math import gcd

# Exhaust the real anchor pencil on three zero-row branches, not just k=37.
# In each family the red parameter is x=2. The center of every anchor
# join is p, so B_L=L intersect M for a common line M through p.
p=(1,1,0)
red={
    1:[(1,0,0),(0,1,0),(-1,1,0),(1,2,0),(0,0,1),(1,1,1),(1,0,1),(0,1,1)],
    2:[(1,0,0),(0,1,0),(1,2,0),(-1,2,0),(0,0,1),(1,1,1),(1,0,2),(0,1,1)],
    15:[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,0,2),(-1,-2,2),(1,2,2),(0,-1,1)]}
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def prim(a):
    d=gcd(*a)
    assert d
    if next(u for u in a if u)<0: d=-d
    return tuple(u//d for u in a)
def det(a,b,c):
    return dot(cross(a,b),c)

target=Counter(sum(t) for t in product(range(2),range(9),range(12)))
def check(A):
    assert len(set(map(prim,A)))==20
    assert all(det(p,r,b) for r in A[1:9] for b in A[9:])
    lines={prim(cross(a,b)) for a,b in combinations(A,2)}
    flats=[{i} for i in range(20)]+[
        {i for i,a in enumerate(A) if not dot(v,a)} for v in lines]+[set(range(20))]
    blocks=[{0},set(range(1,9)),set(range(9,20))]
    assert all(any(len(G&F)==1 for G in blocks) for F in flats)
    regions=set()
    for v in lines:
        for a in A:
            if dot(v,a): continue
            w=cross(v,a)
            flag=[(dot(z,v),dot(z,w),dot(z,a)) for z in A]
            for s,t,u in product((-1,1),repeat=3):
                regions.add(sum(1<<j for j,(h,k,l) in enumerate(flag)
                                if (s*h or t*k or u*l)>0))
    assert len(regions)==2+2*sum(len({prim(cross(a,b)) for b in A[:i]})
                                for i,a in enumerate(A) if i)==216
    three=match=both=0
    for base in regions:
        if sum((base^(1<<i)) in regions for i in range(20))!=3: continue
        three+=1
        masks=tuple(r^base for r in regions)
        if Counter(m.bit_count() for m in masks)!=target: continue
        match+=1
        up=[sum(1<<j for j,v in enumerate(masks) if v&w==w) for w in masks]
        principal=set(up)
        # A join exists exactly when the intersection of the two upper
        # sets is principal. A finite join-semilattice with bottom is a lattice.
        both+=all(a&b in principal for a,b in combinations(up,2))
    return len(lines),three,match,both

for typ,R in red.items():
    S=sorted({prim(cross(a,b)) for a,b in combinations(R,2) if det(a,b,p)})
    assert len(S)==11
    # M=(1,-1,k); its omitted member z=0 contains a red, so fails independence.
    # A finite k is critical iff M passes through a red or through the
    # intersection of two supports. These are precisely the changes of
    # triple incidences: two blues span M, and a red-red line either is a
    # support or contains p. No orientation change is possible between cuts.
    events=R+[cross(L,T) for L,T in combinations(S,2)]
    cuts=sorted({Fraction(v[1]-v[0],v[2]) for v in events if v[2]})
    for k in cuts+[None]:
        M=(0,0,1) if k is None else (k.denominator,-k.denominator,k.numerator)
        B=[prim(cross(L,M)) for L in S]
        assert len(set(B))<11 or any(not det(p,r,b) for r in R for b in B)
    samples=[cuts[0]-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]+[cuts[-1]+1]
    profiles=Counter()
    for q in samples:
        M=(q.denominator,-q.denominator,q.numerator)
        B=[prim(cross(L,M)) for L in S]
        profiles[check([p]+R+B)]+=1
    print("type",typ,"red x=2; invalid projective parameters",len(cuts)+1,
          "open cells",len(samples),
          "cell counts by (rank-two flats, three-wall bases, histogram matches, lattices among matches)",
          sorted(profiles.items()),flush=True)
```
