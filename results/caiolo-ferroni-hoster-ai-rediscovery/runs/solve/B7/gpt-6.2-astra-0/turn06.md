```python
# Modular joins of projective geometries: the petals have one common flat.
# k is the rank of the common flat; the i-th petal has rank k+d_i over GF(q_i).
# For k>=2 all fields agree. For k=0,1 arbitrary field orders are allowed.
from functools import lru_cache as memo
from itertools import product
from math import comb, log, exp
import random, time, numpy as np, sympy as sp
C=memo(None)
@C
def G(n,j,q):
    if j==0 or j==n:return 1
    return G(n-1,j-1,q)+q**j*G(n-1,j,q)
def flats(k,Q,P,r):
    for j in range(k+1):
        for D in product(*(range(d+1) for d,q in P)):
            m=j+sum(D)
            if m>=r:continue
            u=G(k,j,Q);T=[]
            for e,(d,q) in zip(D,P):
                u*=G(d,e,q)*q**((k-j)*e)
                if e:T.append((e,q))
            yield m,u,j,tuple(sorted(T))
@C
def FH(k,Q,P,r):
    if r==0:return (1,),(1,)
    diff=[0]*(r+2);h=[0]*(r+1)
    for m,u,j,T in flats(k,Q,P,r):
        v=FH(j,Q if j>=2 else 1,T,m)[0]
        d=r-m;u*=(-1)**d
        for i,b in enumerate(v):
            a=u*b
            h[i+d]+=a;diff[i]-=a;diff[i+d+1]+=a
    f=[];a=0
    for b in diff[:-1]:
        a+=b;f.append(a)
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f),tuple(h[:-1])
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def sign_at(g,v):
    a,b=float(v).as_integer_ratio(); z=g[-1];power=b
    for c in g[-2::-1]:
        z=z*a+c*power;power*=b
    return (z>0)-(z<0)
def certify(g):
    n=len(g)-1;lv=[log(i) for i in g]
    a=(lv[0]-lv[-1])/n
    w=[b-lv[0]+j*a for j,b in enumerate(lv)]
    roots=np.roots([exp(i-max(w)) for i in reversed(w)])
    z=sorted(abs(i) for i in roots);ratio=min(b/a for a,b in zip(z,z[1:]))
    if all(sign_at(g,-exp(a)*(b*c)**0.5)==(-1)**i for i,(b,c) in enumerate(zip(z,z[1:]),1)):
        return ratio
    t=sp.Symbol("t");p=sp.Poly.from_list(g[::-1],t)
    return ratio if all(f.count_roots(-sp.oo,0)==f.degree() for f,e in p.sqf_list()[1]) else -1
rng=random.Random(9167); start=time.monotonic();seen=set();best={}
for trial in range(12000):
    k=rng.choice([0,1,1,2,3,4,5,6,7,8,9]);Q=rng.choice([2,3,7,32,256])
    r=rng.randint(max(k+2,5),16)
    cuts=sorted(rng.sample(range(1,r-k),rng.randint(1,min(3,r-k-1))))
    D=[b-a for a,b in zip([0]+cuts,cuts+[r-k])]
    P=tuple(sorted((d,Q if k>=2 else rng.choice([2,3,16,256,2**16])) for d in D))
    Q=Q if k>=2 else 1
    s=rng.randint(max(5,r-5),r)
    key=k,Q,P,s
    if key in seen:continue
    seen.add(key)
    h=FH(*key)[1];g=gamma(h);v=certify(g)
    if v<0:
        print("FOUND",key,"H=",h,"gamma=",g,flush=True);break
    if v<best.get(s,(1e99,))[0]:best[s]=v,key
    if time.monotonic()-start>160:break
print("exactly tested",len(seen),"parameter tuples;",round(time.monotonic()-start,1),"seconds")
print("smallest gamma-root separation by rank:",sorted(best.items()))
```
