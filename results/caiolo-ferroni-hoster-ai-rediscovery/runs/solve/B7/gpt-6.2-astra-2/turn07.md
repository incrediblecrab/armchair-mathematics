```python
# Glue projective geometries along a common flat, then truncate. This makes
# the density along a flag depend on when it first enters the common flat.
# Write V=C + V_1 + ... + V_m (direct sum), and take all projective points in
# the union of C+V_i. For dim C=1 the factors can have different field sizes:
# this is the matroid parallel connection along their common point.
#
# A flat type (d,k_1,...,k_m) records its common intersection dimension and
# the projected dimensions in the private summands. Its restriction is the
# same construction with these smaller dimensions. In a flat (D,K_i), the
# multiplicity of type (d,k_i) is
# [D choose d]_q prod_i [K_i choose k_i]_{q_i} q_i^((D-d) k_i).
import math, random, numpy as np
from itertools import product
from functools import lru_cache as memo

@memo(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@memo(None)
def gf(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]

def incr(a,b,c,scale):
    for i,x in enumerate(b):
        for j,y in enumerate(c):
            a[i+j]+=x*y*scale

def bad(a):
    if len(a)<=2:return False
    if len(a)==3:return a[1]**2<4*a[0]*a[2]
    s=(math.log(a[0])-math.log(a[-1]))/(len(a)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(a)]
    z=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-6*max(1e-50,abs(x)) for x in z):
        import sympy as sp
        p=sp.Poly.from_list(list(reversed(a)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False

def run(c,ks,qs,cap):
    top=(c,)+ks
    r=min(sum(top),cap)
    # F on every proper lower interval; totals[j] sums these F's over
    # all j-flats of the ambient matroid, for simultaneous truncations.
    totals=[[0]*(j//2+1) for j in range(r)]
    F={}
    def mult(t,u):
        return gb(t[0],u[0],qs[0])*math.prod(
            gb(K,k,q)*q**((t[0]-u[0])*k)
            for K,k,q in zip(t[1:],u[1:],qs))
    for t in product(*(range(v+1) for v in top)):
        j=sum(t)
        if j>=r:continue
        f=[0]*(j//2+1)
        if j==0:f=[1]
        else:
            for u in product(*(range(v+1) for v in t)):
                d=j-sum(u)
                if d:incr(f,F[u],gf(d),(-1)**(d+1)*mult(t,u))
        F[t]=f
        n=mult(top,t)
        for i,x in enumerate(f):totals[j][i]+=n*x
    best=(float('inf'),0)
    for k in range(5,r+1):
        a=[0]*((k-1)//2+1)
        for j in range(k):
            d=k-j
            incr(a,totals[j],gf(d-1),(-1)**(d+1))
        if bad(a):
            print("FOUND: common dim, private dims, field sizes, truncation rank, gamma",c,ks,qs,k,a,flush=True)
            return None
        if len(a)==3:best=min(best,(a[1]**2/(4*a[0]*a[2]),k))
    return best

random.seed(3853)
best=(float('inf'),None)
for it in range(650):
    c=random.choice([1,1,1,2,3,4,5])
    m=random.choice([2,2,2,3,3,4])
    ks=tuple(random.randint(1,{2:10,3:5,4:3}[m]) for _ in range(m))
    pool=[2,3,7,31,257,65537]
    qs=tuple(random.choice(pool) for _ in ks) if c==1 else (random.choice(pool),)*m
    ans=run(c,ks,qs,17)
    if ans is None:break
    if ans[0]<best[0]:best=(ans[0],(c,ks,qs,ans[1]))
    if (it+1)%130==0:print("instances",it+1,"smallest quadratic ratio",best,flush=True)
```
