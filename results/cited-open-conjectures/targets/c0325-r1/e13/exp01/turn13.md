```python
from itertools import combinations, product
from collections import Counter
from math import gcd

# Positive control for the same quadratic search: set every anchor-join
# center to p. All blue-pair determinant rows must then vanish identically.
# Use type 1 with red parameter x=2; specialize the anchor pencil to M.
def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def prim(v):
    d=gcd(*v)
    assert d
    if next(u for u in v if u)<0: d=-d
    return tuple(u//d for u in v)
def det(a,b,c):
    return dot(cross(a,b),c)

p=(1,1,0)
R=[(1,0,0),(0,1,0),(-1,1,0),(1,2,0),(0,0,1),(1,1,1),(1,0,1),(0,1,1)]
S=sorted({prim(cross(a,b)) for a,b in combinations(R,2) if det(a,b,p)})
assert len(S)==11
def point_on(L,k):
    return cross(L,(1,-1,k))
# Each point_on is affine-linear in k. Three evaluations certify all
# coefficients of every degree-at-most-two determinant, including zero rows.
assert all(det(point_on(L,k),point_on(T,k),p)==0
           for L,T in combinations(S,2) for k in (-1,0,1))
M=(1,-1,37)
B=[prim(cross(L,M)) for L in S]
A=[p]+R+B
n=len(A)
assert len(set(map(prim,A)))==n==20
assert all(det(p,r,b)!=0 for r,b in product(R,B))
blocks=[{0},set(range(1,9)),set(range(9,20))]
# Rank-one, rank-two and rank-three flats in the matroid of the forms.
lines={prim(cross(a,b)) for a,b in combinations(A,2)}
flats=[frozenset([i]) for i in range(n)]
flats.extend(frozenset(i for i,a in enumerate(A) if not dot(L,a)) for L in lines)
flats.append(frozenset(range(n)))
assert all(any(len(G&F)==1 for G in blocks) for F in flats)
unsafe={i for i in range(n) if any(i not in G and len(G&F)>=2
        for F in flats[n:-1] if i in F for G in blocks)}
print("blue normals, in support order",B)
print("independent transversals",len(R)*len(B),"flats by rank",(20,len(lines),1),
      "unsafe counts (p,red,blue)",[len(G&unsafe) for G in blocks])

# Visit every chamber via its flags (vertex, incident edge, chamber) on
# the unit sphere; signs are those of v + epsilon*w + epsilon^2*a.
regions=set()
for v in lines:
    for a in A:
        if dot(v,a): continue
        w=cross(v,a)
        flag=[(dot(z,v),dot(z,w),dot(z,a)) for z in A]
        for s,t,u in product((-1,1),repeat=3):
            regions.add(sum(1<<i for i,(h,j,k) in enumerate(flag)
                            if (s*h or t*j or u*k)>0))
# Independent region-count check by successive plane insertions.
assert len(regions)==2+2*sum(len({prim(cross(a,b)) for b in A[:i]})
                            for i,a in enumerate(A) if i)
target=Counter(a+b+c for a,b,c in product(range(2),range(9),range(12)))
walls=Counter()
matching=[]
failed=[]
for base in sorted(regions):
    w=sum(base^(1<<i) in regions for i in range(n))
    walls[w]+=1
    if w!=3: continue
    masks=sorted((r^base for r in regions),key=lambda m:(m.bit_count(),m))
    if Counter(m.bit_count() for m in masks)!=target: continue
    matching.append(base)
    up=[sum(1<<j for j,y in enumerate(masks) if x&y==x) for x in masks]
    for i,j in combinations(range(len(masks)),2):
        common=up[i]&up[j]
        assert common
        h=(common&-common).bit_length()-1
        if common&~up[h]:
            failed.append((base,masks[i],masks[j]))
            break
print("regions",len(regions),"wall counts",sorted(walls.items()))
print("target histogram",[target[k] for k in range(n+1)])
print("matching bases",len(matching),"join failures",failed,"example good base mask",
      next((b for b in matching if all(z[0]!=b for z in failed)),None))
```
