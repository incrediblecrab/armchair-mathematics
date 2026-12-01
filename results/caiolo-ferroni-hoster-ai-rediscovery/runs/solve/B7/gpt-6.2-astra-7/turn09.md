```python
# Glue PG(a-1,q) and PG(b-1,Q) along a rank-c subspace, where
# GF(q) is a subfield of GF(Q). Include all Q-points on the second side,
# even on the common span. Test the resulting matroids and their truncations.
from functools import lru_cache
from math import comb
import numpy as np
import sympy as sp
import time

@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

@lru_cache(None)
def avoid(n,k,c,q,Q):
    # k-dimensional Q-subspaces avoiding the nonzero rational points
    # of a specified GF(q)^c. Mobius inversion on rational subspaces.
    return sum((-1)**i*q**comb(i,2)*ga(c,i,q)*ga(n-i,k-i,Q)
               for i in range(min(c,k)+1))

@lru_cache(None)
def gap(k):
    return [(-1)**i*comb(k-i,i) for i in range(k//2+1)]

def add(g,h,f,s):
    for i,x in enumerate(h):
        for j,y in enumerate(f):g[i+j]+=s*x*y

def compute(q,Q,A,B,cap):
    aug={}; best=(2,None); total=0; exact_fallback=0
    for R,a,b,c in sorted((a+b-c,a,b,c) for a in range(A+1) for b in range(B+1)
                          for c in range(min(a,b)+1) if a+b-c<=cap):
        if not R:
            aug[a,b,c]=[1];continue
        # Row d counts flags ending at a proper flat of rank d, weighted
        # by that lower interval's dual augmented gamma-polynomial.
        rows=[[0]*(d//2+1) for d in range(R)]
        for h in range(c+1):
            t=ga(c,h,q)
            for p in range(a-c+1):
                u=t*ga(a-c,p,q)*q**((c-h)*p)
                for k in range(b-h+1):
                    d=h+p+k
                    if d>=R:continue
                    mult=u*avoid(b-h,k,c-h,q,Q)
                    if not mult:continue
                    H=aug[h+p,h+k,h]
                    for i,x in enumerate(H):rows[d][i]+=mult*x
        f=[0]*(R//2+1)
        for d,row in enumerate(rows):
            k=R-d
            add(f,row,gap(k),(-1)**(k-1))
        aug[a,b,c]=f
        if not (a>c and b>=c and c>0):continue
        for r in range(5,R+1):
            # Subtract the two expressions for xH and H in Prop. 4.7.
            # Only proper lower intervals occur, hence truncation is free.
            g=[0]*((r-1)//2+1)
            for d,row in enumerate(rows[:r]):
                k=r-d
                add(g,row,gap(k-1),(-1)**(k-1))
            assert all(x>0 for x in g)
            total+=1
            if len(g)==3:
                delta=g[1]**2-4*g[0]*g[2]
                if delta<0:
                    print("COUNTEREXAMPLE",q,Q,a,b,c,r,g,delta,flush=True);raise SystemExit
                s=(delta/g[1]**2)**0.5
            else:
                # Locate possible separating test points; certify their signs
                # by exact rational evaluation rather than trusting roots().
                n=len(g)-1
                scale=g[n-1]/g[n]
                v=np.array([(x/g[0]) for x in g])
                z=np.roots(v[::-1]/max(v))
                ok=all(w.real<0 and abs(w.imag)<1e-6*abs(w.real) for w in z)
                if ok:
                    z=sorted((-w.real for w in z))
                    for j,(u,vv) in enumerate(zip(z,z[1:]),1):
                        l,m=float((u+vv)/2).as_integer_ratio()
                        if sum(x*(-l)**i*m**(n-i) for i,x in enumerate(g))*(-1)**j<=0:
                            ok=False;break
                if not ok:
                    exact_fallback+=1
                    P=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
                    if sum(e for _,e in P.intervals())<n:
                        print("COUNTEREXAMPLE",q,Q,a,b,c,r,g,flush=True);raise SystemExit
                    continue
                s=min((v-u)/(v+u) for u,v in zip(z,z[1:]))
            if s<best[0]:best=s,(a,b,c,r)
    return total,best,exact_fallback
start=time.monotonic()
for q,Q in [(2,4),(2,16),(2,256),(2,65536),(4,16),(4,256),(8,64),(16,256),(16,65536),(64,4096)]:
    result=compute(q,Q,10,10,16)
    print(q,Q,result,"elapsed",round(time.monotonic()-start,1),flush=True)
```
