```python
from math import comb, log
from functools import cache
from random import Random
import numpy as np, sympy as sp,time
z=sp.Symbol("z");rng=Random(84728)
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+1+i)*comb(d-i,i) for i in range(d//2+1))
def rows(a,n,q): # q=0 for uniform; q<0 affine; truncated to a
    return tuple(tuple(1 if j in (0,i) else (comb(N,j) if q==0 else G(N,j,q) if q>0 else (-q)**(N-j)*G(N-1,j-1,-q)) for j in range(i+1)) for i in range(a+1) for N in [n if i==a else i])
@cache
def kern(a,b):return tuple((i,j,a+b-i-j,K(a+b-i-j)) for i in range(a+1) for j in range(b+1) if i+j!=a+b)
def compute(A,B,R):
    fs={};r=len(A)-1;s=len(B)-1
    for a in range(min(r,R-1)+1):
        for b in range(min(s,R-1-a)+1):
            if a+b==0:fs[0,0]=(1,);continue
            f=[0]*((a+b)//2+1)
            for i,j,d,k in kern(a,b):
                w=A[a][i]*B[b][j]
                for u,v in enumerate(fs[i,j]):
                    t=v*w
                    for p,h in enumerate(k):f[u+p]+=t*h
            fs[a,b]=f
    f=[0]*((R-1)//2+1)
    for (i,j),g in fs.items():
        w=-A[r][i]*B[s][j];k=K(R-1-i-j)
        for u,v in enumerate(g):
            t=v*w
            for p,h in enumerate(k):f[u+p]+=t*h
    return tuple(f)
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    if max(h)>650:return 0
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-6*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
qs=[0,0,2,4,16,256,2**24,-2,-16,-256]
best={};t0=time.time()
for it in range(50000):
    R=rng.randrange(5,17);a=rng.randrange(2,R+1);b=rng.randrange(max(1,R-a),R+1)
    def param(s):
        q=rng.choice(qs)
        n=s+rng.choice([0,1,2,4,8,16] if q else [0,1,4,17,100,2**16,2**50,2**200])
        return (s,n,q)
    p=param(a);q=param(b)
    g=compute(rows(*p),rows(*q),R);v=score(g)
    if v>1:print('FOUND',R,p,q,g);break
    if R not in best or v>best[R][0]:best[R]=(v,p,q)
    if time.time()-t0>235:break
print(it+1,best)
```
