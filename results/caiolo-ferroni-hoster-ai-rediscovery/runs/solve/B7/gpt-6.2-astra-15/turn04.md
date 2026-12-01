```python
# Each run is isolated. Do the parameter sweep and its exact checks in this run.
from functools import lru_cache as memo
from itertools import product, combinations_with_replacement
from math import comb, log
import numpy as np, sympy as sp, time
start=time.time()
@memo(None)
def g(d): return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def qb(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
def T(r,n): return ('u',r,n)
def pg(r,q):return ('p',r,q)
def cut(r,U):
    if r==U[1]:return U
    if r<=1:return pg(r,1)
    if U[0]=='u':return T(r,U[2])
    if U[0]=='p' and U[2]==1:return T(r,U[1])
    return ('t',r,U[2] if U[0]=='t' else U)
def direct(*Us):
    L=tuple(sorted(W for U in Us for W in (U[2] if U[0]=='d' else [U]) if W[1]))
    return ('d',sum(U[1] for U in L),L) if len(L)>1 else L[0] if L else pg(0,1)
def cone(c,U,q):
    if not c:return U
    if not U[1] or U[0]=='p' and U[2]==q or U[1]==1:return pg(c+U[1],q)
    return ('c',c+U[1],(c,U,q))
@memo(None)
def Q(U):
    t,r,a=U
    if t=='p':return [(pg(r-j,a),qb(r,j,a)) for j in range(r+1)]
    if t=='u':return [(T(r-j,a-j),comb(a,j)) for j in range(r)]+[(pg(0,1),1)]
    if t=='t':return [(cut(r-j,V),v) for V,v in Q(a) if (j:=a[1]-V[1])<r]+[(pg(0,1),1)]
    D={}
    def add(V,v): D[V]=D.get(V,0)+v
    if t=='d':
        D={pg(0,1):1}
        for A in a:
            E,D=D,{}
            for V,v in E.items():
                for W,w in Q(A): add(direct(V,W),v*w)
    if t=='c':
        c,A,q=a
        for V,v in Q(A):
            for j in range(c+1):
                add(cone(c-j,V,q),v*qb(c,j,q)*q**((c-j)*(A[1]-V[1])))
    return list(D.items())
@memo(None)
def H(U):
    r=U[1]
    if not r:return [1]
    a=[(-1)**(r+1)*v for v in g(r-1)]
    for V,v in Q(U):
        j=r-V[1]
        if not 0<j<r:continue
        v*=(-1)**(j+1)
        for k,b in enumerate(g(j)):
            for l,e in enumerate(H(V)):a[k+l]+=v*b*e
    return a
best=(1000,); tested=0;z=sp.Symbol('z')
def check(U):
    global best,tested
    a=H(U); n=len(a)-1
    s=(a[0]/a[-1])**(1/n)
    roots=np.roots([b/a[0]*s**k for k,b in enumerate(a)][::-1])
    tested+=1
    if max(abs(x.imag) for x in roots)>1e-5:
        f=sp.Poly.from_list(a[::-1],z)
        if sum(m for _,m in f.intervals())!=n:
            print('FOUND',U,a,f.intervals(),flush=True);raise SystemExit
    R=sorted(abs(x) for x in roots)
    sep=min(log(v/u) for u,v in zip(R,R[1:]))
    if sep<best[0]: best=sep,U,a
for q in (2,3,7,31):
    for c in (0,1,2,4):
        for k in (2,3,4):
            for p in combinations_with_replacement(range(1,5 if k==2 else 4),k):
                U=cone(c,direct(*(pg(s,q) for s in p)),q)
                for r in range(5,U[1]+1):check(cut(r,U))
    Q.cache_clear();H.cache_clear()
print('bouquets',tested,best,time.time()-start,flush=True)
rng=np.random.default_rng(16)
for j in range(450):
    Us=[]
    for i in range(int(rng.integers(2,5))):
        d=int(rng.integers(1,5));q=int(rng.choice([1,2,3,7,101]))
        U=T(d,d+int(rng.choice([1,3,9,99,99999]))) if rng.random()<.5 else pg(d,q)
        if Us and rng.random()<.4:
            U=direct(Us.pop(),U); U=cut(int(rng.integers(2,U[1]+1)),U)
        Us.append(U)
    U=direct(*Us)
    for r in range(5,U[1]+1):check(cut(r,U))
    if j%20==0:Q.cache_clear();H.cache_clear()
    if time.time()-start>200:break
print('all',tested,best,time.time()-start)
```
