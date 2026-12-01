```python
from math import comb, log, exp
from functools import lru_cache as memo
from random import Random
import numpy as np

def ch(n,k):return comb(n,k) if 0<=k<=n else 0
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def ker(k):return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(ker(d-s+aug-1)):a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)
def geom(kind,r,q):
    return [(kind,j,q if kind!='U' or j==r else j) for j in range(r+1)]
def atoms(t):
    k,r,q=t
    return (q**r-1)//(q-1) if k=='P' else (q**(r-1) if r else 0) if k=='A' else (q if r else 0)
@memo(None)
def flats(t):
    k,r,q=t
    return tuple(zip(geom(k,r,q),[(Q(r,j,q) if k=='P' else (q**(r-j)*Q(r-1,j-1,q) if j else 1) if k=='A' else ch(q,j)) for j in range(r)]+[1]))
@memo(None)
def span(t,b):
    if b<t[1]:return 0
    return ch(atoms(t),b)-sum(m*span(v,b) for v,m in flats(t)[:-1])
@memo(None)
def augprod(t,b):
    d=t[1]+b
    if not d:return (1,)
    rows=[[0]*(s//2+1) for s in range(d)]
    for v,m in flats(t):
        for i in range(b+1):
            s=v[1]+i
            if s==d:continue
            n=m*ch(b,i)
            for k,x in enumerate(augprod(v,i)):rows[s][k]+=n*x
    return poly(rows,d,1)
@memo(None)
def level(M,N):
    r=M[1];d=r+N[1]
    rows=[[0]*(s//2+1) for s in range(d)]
    for a,m in flats(M)[:-1]:
        da=r-a[1]
        for j in range(da+N[1]):
            n=m*sum(w*span(t,j) for t,w in flats(N) if 0<=j-t[1]<da)
            if n:
                row=rows[a[1]+j]
                for i,x in enumerate(augprod(a,j)):row[i]+=n*x
    for v,m in flats(N)[:-1]:
        for i,x in enumerate(augfree(M,v)):rows[r+v[1]][i]+=m*x
    return rows
@memo(None)
def augfree(M,N):return poly(level(M,N),M[1]+N[1],1)
def certified(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    l=[log(c) for c in g];s=(l[0]-l[-1])/(len(g)-1)
    l=[v+i*s for i,v in enumerate(l)]
    zs=sorted(np.roots([exp(v-max(l)) for v in l[::-1]]),key=lambda z:z.real)
    sign=(-1)**(len(g)-1)
    for a,b in zip(zs,zs[1:]):
        if a.imag or b.imag:break
        u,v=float((a.real+b.real)/2*exp(s)).as_integer_ratio();sign=-sign
        if sign*sum(c*u**i*v**(len(g)-1-i) for i,c in enumerate(g))<=0:break
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(list(g[::-1]),sp.Symbol('t'))
    return sum(k for _,k in p.intervals())==p.degree()
rng=Random(6013);total=0;least=(1e100,None)
for _ in range(500):
    def draw():
        r=rng.randint(2,8);k=rng.choice(['P','U','A'])
        return (k,r,rng.choice([2,5,17,101,1009]) if k!='U' else rng.choice([r,r+1,3*r,10**3,10**7]))
    M,N=draw(),draw()
    lev=level(M,N)
    for d in range(5,len(lev)+1):
        g=poly(lev,d,0);total+=1
        if len(g)==3:
            ratio=g[1]**2/(4*g[0]*g[2])
            if ratio<least[0]:least=(ratio,(M,N,d))
        if not certified(g):
            print("COUNTEREXAMPLE: truncation of free product",M,N,d,g);raise SystemExit
print("Free products and their truncations:",total,"exact real-rootedness checks; no counterexample. Closest quadratic:",least)
``
