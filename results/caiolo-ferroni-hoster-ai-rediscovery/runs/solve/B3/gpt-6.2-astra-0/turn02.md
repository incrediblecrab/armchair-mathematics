```python
from pathlib import Path
Path('geom.py').write_text('''
from functools import cache
from math import comb
from collections import Counter
import sympy as sp

@cache
def gb(n,k,q):
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

O=()
def pg(r,q):
    return O if not r else (("p",r,q if r>=2 else 1),)
def tr(T,r):
    if r>=rk(T): return T
    if r==0: return O
    if r==1: return pg(1,1)
    if len(T)==1 and T[0][0]=="t": T=T[0][2]
    return (("t",r,T),)
def prod(*Ts):
    return tuple(sorted(sum(Ts,())))
@cache
def rk(T):
    return sum(t[1] for t in T)

@cache
def down(T):
    if not T: return {O:1}
    if len(T)>1:
        a,b=T[:1],T[1:]
        l=Counter()
        for u,m in down(a).items():
            for v,n in down(b).items(): l[prod(u,v)]+=m*n
        return dict(l)
    t=T[0]
    c,r,arg=t
    if c=="p": return {pg(i,arg):gb(r,i,arg) for i in range(r+1)}
    if c=="t": return {**{u:n for u,n in down(arg).items() if rk(u)<r},T:1}
    if c=="c": # projective cone of vertex dimension one over a q-represented base
        l=Counter({O:1})
        for u,n in down(arg[0]).items():
            q=arg[1]
            l[cone(u,q)]+=n
            if u: l[u]+=n*q**rk(u)
        return dict(l)
    if c=="a": # affine geometry of matroid rank r
        q=arg
        return {O:1,**{aff(i,q):q**(r-i)*gb(r-1,i-1,q) for i in range(1,r+1)}}
    if c=="d": # Dowling lattice: zero block of size z; k nonzero blocks
        l=Counter()
        from sympy.utilities.iterables import partitions
        from math import factorial
        for z in range(r+1):
            for part in partitions(r-z):
                k=sum(part.values())
                mult=factorial(r)*arg**(r-z-k)//(factorial(z)*__import__("math").prod(factorial(b)**h*factorial(h) for b,h in part.items()))
                u=prod(dow(z,arg),*(dow(b-1,1) for b,h in part.items() for _ in range(h)))
                l[u]+=mult
        return dict(l)
    raise ValueError(T)

def aff(r,q): return pg(r,1) if r<=1 else (("a",r,q),)
def dow(r,g): return pg(r,1) if r<=1 else (("d",r,g),)
def cone(T,q):
    if not T or len(T)==1 and T[0][0]=="p" and (rk(T)==1 or T[0][2]==q):
        return pg(rk(T)+1,q)
    return (("c",rk(T)+1,(T,q)),)
@cache
def inv(T):
    d=down(T)
    m=Counter(d)
    m[T]=1
    # row of inverse of unitriangular down-counts matrix
    for u in sorted((u for u in d if u!=T),key=rk,reverse=True):
        m[u]=-m[u]
        for v,n in down(u).items():
            if v!=u: m[v]+=m[u]*n
    return dict(m)
@cache
def H(T):
    if not T: return (1,)
    r=rk(T); m=inv(T)
    p=[0]*r; p[0]=abs(m[O])
    for u,n in m.items():
        d=r-rk(u)
        if d<2: continue
        for i,b in enumerate(H(u)):
            for j in range(1,d): p[i+j]+=abs(n)*b
    assert p==p[::-1], (T,p)
    return tuple(p)
def gam(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(1+d//2):
        a=p[i]; g.append(a)
        for j in range(d-2*i+1): p[i+j]-=a*comb(d-2*i,j)
    assert not any(p)
    return g
def clear():
    for f in (down,inv,H,rk): f.cache_clear()
def rat(g):
    if len(g)!=3: return None
    return g[1]**2/(4*g[0]*g[2]) if g[2] else float("inf")
''')
from geom import *
for T in [pg(5,1),pg(5,2),tr(pg(8,3),5),dow(5,3),aff(5,3),cone(aff(4,3),3)]:
 print(T,H(T),gam(H(T)),rat(gam(H(T))))
```

