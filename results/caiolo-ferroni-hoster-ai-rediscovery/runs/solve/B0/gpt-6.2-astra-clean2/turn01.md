```python
from pathlib import Path
p=Path('/tmp/cfh_search.py')
p.write_text('''
from functools import lru_cache as memo
from math import comb
import numpy as np
from itertools import product
from collections import Counter
import sympy as sp

@memo(None)
def qb(n,k,q):
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)

# Types: (g,r,q) = lattice of subspaces of an r-space over GF(q);
# q=1 means Boolean. (t,r,M) = rank r truncation; (p, Ms) = direct sum.
one=('g',0,1)
def geom(r,q=1):
    if r<2: q=1
    return ('g',r,q)
@memo(None)
def rk(M):
    if M[0]=='p': return sum(map(rk,M[1]))
    return M[1]
def trunc(M,r):
    if rk(M)==r: return M
    if r<=1: return geom(r)
    if M[0]=='t': M=M[2]
    return ('t',r,M)
def prod(*Ms):
    Ms=[m for M in Ms for m in (M[1] if M[0]=='p' else (M,)) if rk(m)]
    b=sum(rk(M) for M in Ms if M[0]=='g' and M[2]==1)
    Ms=[M for M in Ms if not (M[0]=='g' and M[2]==1)]
    if b: Ms.append(geom(b))
    if not Ms: return one
    if len(Ms)==1: return Ms[0]
    return ('p',tuple(sorted(Ms)))

@memo(None)
def subs(M):
    r=rk(M)
    if M[0]=='g':
        return {geom(k,M[2]):qb(r,k,M[2]) for k in range(r+1)}
    if M[0]=='t':
        D={k:v for k,v in subs(M[2]).items() if rk(k)<r}
        D[M]=1
        return D
    if M[0]=='p':
        A,B=M[1][0],prod(*M[1][1:])
        D=Counter()
        for a,u in subs(A).items():
            for b,v in subs(B).items(): D[prod(a,b)]+=u*v
        return dict(D)
    return more_subs(M)
@memo(None)
def qpoly(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

@memo(None)
def gam(M):
    r=rk(M)
    if r==0: return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    for m,c in subs(M).items():
        k=rk(m)
        if k==r: continue
        a=A[k]
        for j,h in enumerate(gam(m)[1]): a[j]+=c*h
    out=[]
    for s in [1,0]:
        g=[0]*((r-s)//2+1)
        for k,a in enumerate(A):
            d=r-k
            for i,v in enumerate(qpoly(d-s)):
                v*=(-1)**(d-1)
                for j,u in enumerate(a): g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
def quality(g):
    g=list(g)
    while len(g)>1 and not g[-1]: g.pop()
    if len(g)<3: return 0
    roots=np.roots([float(v/g[0]) for v in reversed(g)])
    return max(abs(z.imag)/max(abs(z),1e-100) for z in roots)
def exactrr(g):
    x=sp.Symbol("x")
    f=sp.Poly.from_list(list(g[::-1]),x)
    return sum(k for _,k in f.intervals())==f.degree()
''')
exec(p.read_text())
for M in [trunc(geom(4),3),geom(5,2),trunc(prod(geom(5,4),geom(4)),6)]:
    print(M,gam(M))
for q in (2,4,16,101):
    print("PG",q,gam(geom(6,q))[0])
```

