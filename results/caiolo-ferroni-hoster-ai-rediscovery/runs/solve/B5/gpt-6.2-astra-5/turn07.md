```python
from math import comb
from functools import lru_cache as memo
from random import Random
import numpy as np
@memo(None)
def Q(n,k,q):return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def ker(k):return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(ker(d-s+aug-1)):a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)
# Rank-homogeneous starting lattice. Store a list of types with rank, and a
# triangular table giving counts of proper lower flats of each type.
def block(kind,r,p):
    return [(i,[((comb(p if i==r else i,j) if kind=='U' else Q(i,j,p) if kind=='P'
                   else p**(i-j)*Q(i-1,j-1,p) if j else 1),j) for j in range(i)]) for i in range(r+1)]
def merge(A,B,cap):
    ra=A[-1][0];rb=B[-1][0]; assert cap<=ra+rb
    keep=[(i,j) for i,(r,_) in enumerate(A) for j,(s,_) in enumerate(B) if r+s<cap]
    idx={v:k for k,v in enumerate(keep)}
    C=[]
    for i,j in keep+[(len(A)-1,len(B)-1)]:
        r,a=A[i];s,b=B[j]
        ab=[(n*m,idx[u,v]) for n,u in a+[(1,i)] for m,v in b+[(1,j)]
            if (u!=i or v!=j) and (u,v) in idx]
        C.append((min(r+s,cap),ab))
    return C
def rankpols(A):
    fs=[]
    for i,(d,lower) in enumerate(A):
        rows=[[0]*(k//2+1) for k in range(d)]
        for n,j in lower:
            a=rows[A[j][0]]
            for k,b in enumerate(fs[j]):a[k]+=n*b
        if i+1==len(A):return [poly(rows,k,0) for k in range(5,d+1)]
        fs.append(poly(rows,d,1) if d else (1,))
def check(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    # Scale geometrically before root finding.
    import math
    log=[math.log(c) for c in g];s=(log[0]-log[-1])/(len(g)-1)
    l=[v+i*s for i,v in enumerate(log)]
    roots=np.roots([math.exp(v-max(l)) for v in l[::-1]])
    if all(abs(z.imag)<1e-6*abs(z) for z in roots):return True
    import sympy as sp
    p=sp.Poly.from_list(list(g[::-1]),sp.Symbol('t'))
    return sum(k for _,k in p.intervals())==p.degree()
def run():
    rng=Random(469)
    tested=0;least=(1e100,None)
    for it in range(1300):
        fac=[]
        def draw(r):
            kind=rng.choice(['P','P','A','U','U'])
            p=rng.choice([2,5,17,257,65537]) if kind!='U' else rng.choice([r,r+1,20,10**3,10**6,10**10])
            fac.append((kind,r,p));return block(kind,r,p)
        A=draw(rng.randint(2,9))
        for _ in range(rng.choice([1,1,2,2,3])):
            r=rng.randint(2,8);B=draw(r)
            cap=rng.randint(max(3,max(A[-1][0],r)-2),min(17,A[-1][0]+r))
            A=merge(A,B,cap);fac.append(cap)
        for d,g in enumerate(rankpols(A),5):
            tested+=1
            if len(g)==3:
                rat=g[1]**2/(4*g[0]*g[2])
                if rat<least[0]:least=(rat,(fac,d))
            if not check(g):
                print("BAD",fac,d,g);return
    print("Iterated direct sums and truncations:",tested,"no candidate; least quadratic ratio",least)
run()
```

