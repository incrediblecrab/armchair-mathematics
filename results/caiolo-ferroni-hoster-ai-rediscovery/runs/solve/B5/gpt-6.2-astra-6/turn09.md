```python
# A full projective flat plus arbitrarily many generic points, followed by
# truncation.  Keep the number of generic points symbolic in the binomial basis.
from functools import lru_cache
from math import comb,log,exp
import numpy as np
@lru_cache(None)
def Q(n,k,q):
    if k in (0,n):return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i));m[:,1,:]-=m[:,0,:]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1):g[s.bit_count()]+=h[-1-s]
    return g
def mat(r,a,q):
    # Recursively count the flags *ending* in a flat with PG component
    # of rank i and Boolean component of rank j.
    @lru_cache(None)
    def f(i,j):
        d=i+j
        arr=np.zeros(1<<max(d-1,0),dtype=object);arr[0]=1
        for u in range(i+1):
            for v in range(j+1):
                k=u+v
                if 0<k<d:
                    arr[1<<(k-1):1<<k]+=Q(i,u,q)*comb(j,v)*f(u,v)
        return arr
    rows=np.zeros((r,1<<(r-1)),dtype=object);rows[0,0]=1
    for j in range(r):
        for i in range(min(r-1-j,a)+1):
            k=i+j
            if k:
                rows[j,1<<(k-1):1<<k]+=Q(a,i,q)*f(i,j)
    return np.array([gamma(row,r) for row in rows],dtype=object)
def score(g):
    if len(g)==3:return g[1]**2/(4*g[0]*g[2])-1
    a=[exp(log(v)-log(g[0])+(log(g[0])-log(g[-1]))*i/(len(g)-1)) for i,v in enumerate(g)]
    z=sorted(np.roots(a[::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>abs(x)*1e-7 for x in z):return -max(abs(x.imag/x) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
best={};n=0
for r in range(5,13):
    for q in (2,7,32,2**12,2**24):
        for a in range(2,r+3):
            m=mat(r,a,q)
            for b in sorted({max(0,r-a),r,4*r,*[int(2**(k*log(q,2)/4)) for k in range(min(25,4*a+1))]}):
                if a+b<r:continue
                g=np.array([comb(b,j) for j in range(r)],dtype=object)@m
                sc=score(g);n+=1
                if r not in best or sc<best[r][0]:best[r]=(sc,(q,a,b))
                if sc<0:
                    print("candidate",r,q,a,b,g,flush=True);raise SystemExit
print("generic additions",n,best)
```

