```python
from functools import lru_cache
from itertools import permutations, combinations_with_replacement
from collections import defaultdict
from math import comb
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def comp(d,n):
    if d<0: return ()
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def art(a):
    return all(x<=i for i,x in enumerate(a))

@lru_cache(None)
def H(n,d):
    T=n*(n-1)//2
    deriv=[h for h in comp(T-d,n) if art(h)] if 0<=d<=T else []
    V=defaultdict(list)
    for v in permutations(range(n)):
        sign=(-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
        for l,h in enumerate(deriv):
            b=tuple(x-y for x,y in zip(v,h))
            if min(b)>=0: V[b].append((l,sign))
    return len(deriv),V

def shift(m,r,c):
    return tuple(max(0,(y-x+m-1)//m) for x,y in zip(r,c))

def blocks(m,r,B):
    n=len(r); w=0; bl={}
    for c in comp(2,n):
        s=shift(m,r,c); d=B-sum(s)
        size,val=H(n,d)
        bl[c]=s,d,w,val
        w+=size
    return w,bl

def mat(rows,w):
    return DomainMatrix.from_dod({i:{j:ZZ(x) for j,x in row.items()}
                                  for i,row in enumerate(rows)},(len(rows),w),ZZ)

def mixed(m,r,B,bl,w):
    n=len(r); rows=[]
    for k in range(1,min(B,n)+1):
        for t in range(1,min(m*k,2)+1):
            for z in comp(2-t,n):
                sz=shift(m,r,z)
                for g in comp(B-k-sum(sz),n):
                    if not art(g): continue
                    a=tuple(x+y for x,y in zip(g,sz))
                    row={}
                    for j in range(n):
                        s,d,start,val=bl[inc(z,j,t)]
                        b=tuple(x-y for x,y in zip(inc(a,j,k),s))
                        for l,v in val.get(b,()): row[start+l]=v
                    if row: rows.append(row)
    return mat(rows,w)

def projection(m,r,B,bl,w):
    n=len(r); rows=[]
    for c in comp(2,n):
        s=shift(m,r,c)
        _,_,start,val=bl[c]
        for g in comp(B-sum(s),n):
            if not art(g): continue
            b=tuple(x+y for x,y in zip(g,s))
            row={start+l:v for l,v in val.get(b,())}
            if row: rows.append(row)
    return mat(rows,w)

for n in (4,5):
    T=n*(n-1)//2
    profiles=list(combinations_with_replacement(range(3),n))
    dims={(r.count(0),r.count(1)):[] for r in profiles}
    unit=[]; image=[]
    for B in range(T+3):
        w,bl=blocks(127,(2,)*n,B)
        K=mixed(127,(2,)*n,B,bl,w).nullspace()
        for r in profiles:
            wr,br=blocks(127,r,B)
            dims[r.count(0),r.count(1)].append(wr-mixed(127,r,B,br,wr).rank())
        # The same projection test at m=1 needs shift=c and excludes (k,t)=(1,2).
        r=(0,)*n
        wr,br=blocks(1,r,B)
        unit.append(wr-mixed(1,r,B,br,wr).rank())
        image.append((projection(1,r,B,bl,w)*K.transpose()).rank())
    print("n",n,"m=1 classical dimensions",unit,"restriction ranks",image,flush=True)
    U=dims[0,0]
    Z=[x-y for x,y in zip(U,dims[1,0])]
    O=[x-y for x,y in zip(U,dims[0,1])]
    D=[x-2*y+z for x,y,z in zip(U,dims[1,0],dims[2,0])]
    errors=[(a,b,B,h-(U[B]-a*Z[B]-b*O[B]+comb(a,2)*D[B]))
            for (a,b),v in dims.items() for B,h in enumerate(v)
            if h!=U[B]-a*Z[B]-b*O[B]+comb(a,2)*D[B]]
    print("m>=2 U,Z,O,D",U,Z,O,D,"quadratic discrepancies",errors,flush=True)
```
