```python
from pathlib import Path
src = r'''
from functools import lru_cache
from itertools import product
from math import comb
import sympy as sp

# g[d] is the gamma-polynomial of 1+x+...+x^d.
@lru_cache(None)
def g(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))

@lru_cache(None)
def qb(n,k,q):
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)

# A bouquet is a configuration of all points in several vector spaces
# over GF(q) meeting along a common c-space, independent modulo it.
# p lists the dimensions of the petals modulo the common space.
def bouquet(q,c,p):
    p=tuple(sorted((v for v in p if v),reverse=True))
    if len(p)<=1: return ('pg',q,c+sum(p))
    return ('bouquet',q,c,p)
def unif(r,n): return ('u',r,n) if r<n else ('pg',1,r)
def rk(T):
    if T[0]=='bouquet': return T[2]+sum(T[3])
    if T[0]=='pg': return T[2]
    if T[0]=='u' or T[0]=='tr': return T[1]
    if T[0]=='ds': return sum(map(rk,T[1]))
    raise ValueError(T)
def ds(*Ts):
    flat=tuple(sorted(U for T in Ts for U in (T[1] if T[0]=='ds' else (T,)) if rk(U)))
    if len(flat)==0: return ('pg',1,0)
    if len(flat)==1: return flat[0]
    return ('ds',flat)
def trunc(r,T):
    if r==0: return ('pg',1,0)
    if r==rk(T): return T
    if T[0]=='tr': return trunc(r,T[2])
    if T[0]=='u': return unif(r,T[2])
    if T[0]=='pg' and T[1]==1: return unif(r,T[2])
    return ('tr',r,T)
@lru_cache(None)
def quot(T):
    # [(isomorphism type of contraction by a flat, multiplicity)]
    tag=T[0]; d=rk(T); zero=('pg',1,0)
    if d==0: return ((T,1),)
    if tag=='pg':
        _,q,d=T
        return tuple((('pg',q,d-j),qb(d,j,q)) for j in range(d+1))
    if tag=='u':
        _,d,n=T
        return tuple((unif(d-j,n-j),comb(n,j)) for j in range(d))+((zero,1),)
    if tag=='tr':
        _,r,U=T
        return tuple((trunc(r-j,Q),v) for Q,v in quot(U) if (j:=rk(U)-rk(Q))<r)+((zero,1),)
    D={}
    def add(Q,m): D[Q]=D.get(Q,0)+m
    if tag=='ds':
        D={zero:1}
        for U in T[1]:
            old,D=D,{}
            for V,v in old.items():
                for W,w in quot(U): add(ds(V,W),v*w)
    elif tag=='bouquet':
        _,q,c,p=T
        for j in range(c+1):
            for S in product(*(range(v+1) for v in p)):
                m=qb(c,j,q)*q**((c-j)*sum(S))
                for v,s in zip(p,S): m*=qb(v,s,q)
                add(bouquet(q,c-j,tuple(v-s for v,s in zip(p,S))),m)
    else: raise ValueError(T)
    return tuple(D.items())
@lru_cache(None)
def h(T):
    r=rk(T)
    if not r: return (1,)
    # A H* = B, A_st=(-1)^d[d+1]_x, B_st=(-x)^d, by 4.6-4.7.
    a=[(-1)**(r+1)*v for v in g(r-1)]
    for Q,m in quot(T):
        j=r-rk(Q)
        if not 0<j<r: continue
        m*=(-1)**(j+1)
        for k,b in enumerate(g(j)):
            for l,e in enumerate(h(Q)): a[k+l]+=m*b*e
    return tuple(a)
z=sp.Symbol('z')
def exact(a):
    f=sp.Poly.from_list(list(a[::-1]),z)
    return sum(m for _,m in f.intervals())==f.degree()
'''
Path('cfh_probe.py').write_text(src)
exec(src)
for T in [unif(3,4),('pg',1,5),('pg',2,5),bouquet(2,1,(2,2)),ds(unif(2,5),unif(3,6))]:
    print(T,h(T),exact(h(T)))
```

