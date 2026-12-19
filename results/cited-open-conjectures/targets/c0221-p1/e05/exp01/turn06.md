```python
from functools import lru_cache
from itertools import permutations, product, combinations_with_replacement
from collections import defaultdict
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def plus(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def staircase(a):
    return all(x<=i for i,x in enumerate(a))

def offset(r,c):
    return tuple(int(y>x) for x,y in zip(r,c))

@lru_cache(None)
def artin(n,d):
    T=n*(n-1)//2
    deriv=[h for h in comp(T-d,n) if staircase(h)] if 0<=d<=T else []
    values=defaultdict(list)
    for v in permutations(range(n)):
        sign=(-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
        for l,h in enumerate(deriv):
            b=tuple(x-y for x,y in zip(v,h))
            if min(b)>=0: values[b].append((l,sign))
    return len(deriv),values

def blocks(r,B):
    n=len(r); w=0; basis={}
    for c in comp(2,n):
        s=offset(r,c)
        d=B-sum(s)
        size,val=artin(n,d)
        basis[c]=s,d,w,val
        w+=size
    return w,basis

def matrix(rows,w):
    return DomainMatrix.from_dod({i:{j:ZZ(x) for j,x in row.items()}
                                  for i,row in enumerate(rows)},(len(rows),w),ZZ)

def mixed(r,B,basis,w):
    n=len(r); rows=[]
    for k in range(1,min(B,n)+1):
        for t in (1,2):
            for z in comp(2-t,n):
                sz=offset(r,z)
                for g in comp(B-k-sum(sz),n):
                    if not staircase(g): continue
                    a=tuple(x+y for x,y in zip(g,sz))
                    row={}
                    for j in range(n):
                        s,d,start,val=basis[plus(z,j,t)]
                        b=tuple(x-y for x,y in zip(plus(a,j,k),s))
                        for l,v in val.get(b,()):
                            row[start+l]=v
                    if row: rows.append(row)
    return matrix(rows,w)

def projection(r,B,full,w):
    rows=[]; n=len(r)
    for c in comp(2,n):
        s=offset(r,c)
        _,_,start,val=full[c]
        for g in comp(B-sum(s),n):
            if not staircase(g): continue
            b=tuple(x+y for x,y in zip(g,s))
            row={start+l:v for l,v in val.get(b,())}
            if row: rows.append(row)
    return matrix(rows,w)

for n in (4,5):
    T=n*(n-1)//2
    profiles=list(combinations_with_replacement(range(3),n))
    dims={r:[] for r in profiles}
    tested=0; largest_gap=0
    for B in range(T+3):
        w,full=blocks((2,)*n,B)
        A=mixed((2,)*n,B,full,w)
        # Rows of K are a rational basis of the unrestricted classical kernel
        # in pure-harmonic coordinates; no modular lifting is used.
        K=A.nullspace()
        assert K.shape[0]==w-A.rank()
        for r in profiles:
            wr,br=blocks(r,B)
            h=wr-mixed(r,B,br,wr).rank()
            S=projection(r,B,full,w)
            image_rank=(S*K.transpose()).rank()
            gap=h-image_rank
            assert gap>=0
            largest_gap=max(largest_gap,gap)
            if gap: print("GAP",n,r,B,h,image_rank,flush=True)
            dims[r].append(h)
            tested+=1
    print("n",n,"exact rational projection tests",tested,"max codimension",largest_gap)
    print("totals indexed by (#zero,#one); remaining residues >=2")
    for a in range(n+1):
        print(a,[sum(dims[(0,)*a+(1,)*b+(2,)*(n-a-b)]) for b in range(n-a+1)])
    print("unrestricted by B",dims[(2,)*n],flush=True)
```
