```python
# Parallel connections of projective geometries and uniform matroids of
# different densities along one point. No common field is required.
from functools import lru_cache as cache
from itertools import product
from math import comb, log
import random, time, numpy as np, sympy as sp
@cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@cache(None)
def g(d):return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))
def piece(r,q):return ('p',r,q)
def uni(r,n):return ('u',r,n)
Z=piece(0,1)
def combine(tag,L):
    L=tuple(sorted(X for X in L if X[1]>(tag=='b')))
    if not L:return piece(int(tag=='b'),1)
    if len(L)==1:return L[0]
    return (tag,sum(X[1] for X in L)-(len(L)-1)*(tag=='b'),L)
def cut(r,X):
    if r==X[1]:return X
    if r<2:return piece(r,1)
    return ('t',r,X)
@cache(None)
def pq(X): # (type, rank, counts avoiding / containing the basepoint)
    t,r,a=X
    out=[]
    for j in range(r+1):
        W=Z if j==r else piece(r-j,a) if t=='p' else uni(r-j,a-j)
        all_=gauss(r,j,a) if t=='p' else 1 if j==r else comb(a,j)
        through=0 if j==0 else gauss(r-1,j-1,a) if t=='p' else 1 if j==r else comb(a-1,j-1)
        out.append((W,all_-through,through))
    return out
@cache(None)
def qu(X):
    t,r,a=X
    if t in 'pu':return tuple((W,n+m) for W,n,m in pq(X))
    if t=='t':return tuple((cut(r-j,W),n) for W,n in qu(a) if (j:=a[1]-W[1])<r)+((Z,1),)
    out={}
    for b in (0,1) if t=='b' else (2,):
        E={():1}
        for U in a:
            L=[(V,(n,m)[b]) for V,n,m in pq(U) if (n,m)[b]] if b<2 else qu(U)
            D={}
            for K,k in E.items():
                for V,v in L:
                    J=tuple(sorted(K+(V,)))
                    D[J]=D.get(J,0)+k*v
            E=D
        for K,k in E.items():
            W=combine('b' if b==0 else 'd',K)
            out[W]=out.get(W,0)+k
    return tuple(out.items())
@cache(None)
def H(X):
    r=X[1]
    if not r:return (1,)
    A=[(-1)**(r+1)*v for v in g(r-1)]
    for V,v in qu(X):
        j=r-V[1]
        if 0<j<r:
            for k,b in enumerate(g(j)):
                for l,e in enumerate(H(V)): A[k+l]+=(-1)**(j+1)*v*b*e
    return tuple(A)
def check(X):
    global best,N
    a=H(X);d=len(a)-1;s=(a[0]/a[-1])**(1/d)
    roots=np.roots([b/a[0]*s**k for k,b in enumerate(a)][::-1]);N+=1
    if max(abs(x.imag) for x in roots)>1e-8:
        f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',X,a,f.intervals());raise SystemExit
    R=sorted(abs(x) for x in roots);sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=(sep,X)
rng=random.Random(789);best=(100,None);N=0;start=time.time()
for it in range(2500):
    L=[]
    for _ in range(rng.randint(2,5)):
        r=rng.randint(2,5)
        q=rng.choice([1,2,7,31,1021,65537])
        L.append(piece(r,q) if rng.random()<.58 else uni(r,r+q))
    X=combine('b',L)
    for r in range(5,X[1]+1):check(cut(r,X))
    if it%10==0:qu.cache_clear();H.cache_clear()
    if time.time()-start>160:break
print('sampled',N,'closest',best,'seconds',round(time.time()-start,1))
```


