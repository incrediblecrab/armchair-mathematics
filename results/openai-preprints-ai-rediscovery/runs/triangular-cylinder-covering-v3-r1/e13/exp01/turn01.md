```python
from pathlib import Path

src = r'''
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    x,y,z=a
    u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)

def prim(a):
    g=gcd(*a)
    return tuple(x//g for x in a)

def plane_polygon(P,ids,n):
    k=max(range(3),key=lambda j:abs(n[j]))
    q={i:(P[i][(k+1)%3],P[i][(k+2)%3]) for i in ids}
    order=sorted(ids,key=q.get)
    def side(i,j,k):
        a,b=sub(q[j],q[i])
        c,d=sub(q[k],q[i])
        return a*d-b*c
    def chain(order):
        out=[]
        for i in order:
            while len(out)>=2 and side(out[-2],out[-1],i)<=0:
                out.pop()
            out.append(i)
        return out[:-1]
    return chain(order)+chain(reversed(order))

def facets(P,ids):
    # Return outward twice-area vectors, one per maximal face.
    ids=tuple(ids)
    faces={}
    for i,j,k in combinations(ids,3):
        v=cross(sub(P[j],P[i]),sub(P[k],P[i]))
        if not any(v):
            continue
        n=prim(v)
        ds=[dot(n,sub(P[t],P[i])) for t in ids]
        if min(ds)<0<max(ds) or min(ds)==max(ds):
            continue
        if max(ds)>0:
            n=tuple(-x for x in n)
        if n in faces:
            continue
        ring=plane_polygon(P,[t for t,d in zip(ids,ds) if not d],n)
        tris=[cross(sub(P[j],P[ring[0]]),sub(P[k],P[ring[0]]))
              for j,k in zip(ring[1:],ring[2:])]
        v=tuple(map(sum,zip(*tris)))
        faces[n]=v if dot(v,n)>0 else tuple(-x for x in v)
    out=tuple(faces.values())
    assert len(out)>=4 and tuple(map(sum,zip(*out)))==(0,0,0)
    return out

def bright4(N,d):
    return sum(abs(dot(n,d)) for n in N)

def candidate_dirs(N):
    ds=set()
    for a,b in combinations(N,2):
        d=cross(a,b)
        if any(d):
            d=prim(d)
            ds.add(max(d,tuple(-x for x in d)))
    return sorted(ds)

def prices(N,T):
    # First price: squared Euclidean area. Second: least cluster/body
    # brightness ratio in one direction, invariant under affine deformation.
    dirs=candidate_dirs(N)
    p=[(d,bright4(N,d)) for d in dirs]
    return (min(F(b*b,16*dot(d,d)) for d,b in p),
            min(F(b,bright4(T,d)) for d,b in p))

def meshprices(P,cells):
    T=facets(P,range(len(P)))
    whole=prices(T,T)[0]
    @lru_cache(None)
    def price(ids):
        a,b=prices(facets(P,sorted(ids)),T)
        return a/whole,b
    masks=range(1,1<<len(cells))
    sets=[frozenset() for _ in range(1<<len(cells))]
    for m in masks:
        bit=m&-m
        sets[m]=sets[m^bit] | frozenset(cells[bit.bit_length()-1])
    return whole,{m:price(sets[m]) for m in masks}

def partitions(m):
    if not m:
        yield ()
        return
    a=m
    while a:
        if a & (m&-m):
            for rest in partitions(m^a):
                yield (a,)+rest
        a=(a-1)&m

def floorroot(x,s):
    return isqrt(x.numerator*s*s//x.denominator)

def rationalroot(x):
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None

V=[(2,2,2),(2,-2,-2),(-2,2,-2),(-2,-2,2)]
P=V+[tuple((x+y)//2 for x,y in zip(a,b)) for a,b in combinations(V,2)]
cells=[(0,4,5,6),(1,4,7,8),(2,5,7,9),(3,6,8,9),
       (4,5,6,8),(4,5,7,8),(9,5,6,8),(9,5,7,8)]
'''
Path("opposite_mesh_exact.py").write_text(src)
exec(src)

whole,cost=meshprices(P,cells)
parts=list(partitions(255))
S=10**14
floors={i:floorroot(v[0],S) for i,v in cost.items()}
low=lambda p:sum(floors[i] for i in p)
near=[p for p in parts if 2*low(p)<=S]
eq=[]
for p in near:
    rr=[rationalroot(cost[i][0]) for i in p]
    assert None not in rr and sum(rr)>=F(1,2), (p,rr)
    if sum(rr)==F(1,2):
        eq.append(p)
aff=lambda p:sum(cost[i][1] for i in p)
affmin=min(map(aff,parts))
affbest=[p for p in parts if aff(p)==affmin]
print("body minimum shadow squared:",whole)
print("cell subsets / partitions:",len(cost),len(parts))
print("Euclidean equality partitions (cell bitmasks):",eq)
print("certified next Euclidean ratio lower bound:",F(min(low(p) for p in parts if p not in eq),S))
print("minimum affine lower screen:",affmin,"minimizers:",affbest)
print("partitions passing strict affine screen:",sum(aff(p)<F(1,2) for p in parts))
```
