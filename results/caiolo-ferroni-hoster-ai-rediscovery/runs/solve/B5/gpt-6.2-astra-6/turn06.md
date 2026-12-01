```python
from math import comb, exp, log
from functools import lru_cache
import numpy as np
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n: return 0
    if k in (0,n): return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i));m[:,1,:]-=m[:,0,:]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1): g[s.bit_count()]+=h[len(f)-1-s]
    return np.array(g,dtype=object)
@lru_cache(None)
def gamatrix(r,q):
    # H=full hyperplane PG(r-2,q), X=arbitrary nonempty set of affine points.
    # Proper affine flats are precisely the affine subspaces meeting X.
    h=r-1
    f=np.zeros((r,1<<h),dtype=object)
    for s in range(1<<h):
        a=[i+1 for i in range(h) if s>>i&1]
        def flags(z,L):
            p=1
            for i in reversed(L):
                p*=Q(z,i,q);z=i
            return p
        f[0,s]=flags(h,a)
        for i,j in enumerate(a):
            # first affine flat: rank j, affine dimension j-1.
            f[j,s]=flags(j-1,a[:i])*flags(h-j+1,[u-j for u in a[i+1:]])
    return np.array([gamma(row,r) for row in f],dtype=object)
def counts(h,k,n,q):
    # X of affine rank k+1, with every <=k+1 points affinely independent.
    # Include-exclude cosets containing at least one of its points.
    out=[1]
    for d in range(h):
        c=sum((-1)**(t-1)*comb(n,t)*Q(h-t+1,d-t+1,q) for t in range(1,min(n,k)+1))
        if n>k: c+=(-1)**k*comb(n-1,k)*Q(h-k,d-k,q)
        out.append(c)
    return out
def fullflat(h,k,q):
    return [1]+[sum(Q(k,e,q)*Q(h-k,d-e,q)*q**((k-e)*(d-e)+k-e) for e in range(max(0,d-h+k),min(k,d)+1)) for d in range(h)]
def score(g):
    if len(g)==3: return g[1]**2/(4*g[0]*g[2])-1
    a=[exp(log(v)-log(g[0])+(log(g[0])-log(g[-1]))*i/(len(g)-1)) for i,v in enumerate(g)]
    z=sorted(np.roots(a[::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>abs(x)*1e-7 for x in z): return -max(abs(x.imag/x) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
for r in (5,6,7,8,9,10,11,12):
    best=(100,None)
    for q in (2,7,32,257,2**14,2**30):
        mat=gamatrix(r,q)
        for k in range(r):
            arr=[("flat",fullflat(r-1,k,q))]
            if k>0:
                arr+=[(n,counts(r-1,k,n,q)) for n in {k+1,max(k+1,q//3),max(k+1,q)}]
            for label,v in arr:
                g=np.array(v,dtype=object)@mat
                sc=score(g)
                if sc<best[0]: best=(sc,(q,k,label))
                if sc<0:
                    print("candidate",r,q,k,label,list(g));raise SystemExit
    print("full hyperplane plus affine flat or arc",r,best,flush=True)
```
