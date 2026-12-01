```python
from math import comb
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def base(r,n,q=1):
    return list(range(r+1)),[{j:(gb(n if i==r else i,j,q) if j<i else 1) for j in range(i+1)} for i in range(r+1)]
def mix(P,Q,r,tw=0):
    a,B=P;b,C=Q
    L=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r]+[(len(a)-1,len(b)-1)]
    idx={v:i for i,v in enumerate(L)}
    return [a[i]+b[j] for i,j in L[:-1]]+[r],[{idx[k,l]:u*v*(tw**((a[i]-a[k])*b[l]) if tw else 1) for k,u in B[i].items() for l,v in C[j].items() if (k,l) in idx} for i,j in L]
def calc(P):
    a,B=P; h=[]
    for i,b in enumerate(B):
        if i==0: h.append([1]);continue
        r=a[i]; D=[0]*(r+2)
        for j,c in b.items():
            if j==i:continue
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(h[j]):
                v=c*t
                D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1): D[k]+=D[k-1]
        h.append(D[:r+1])
    v=h[-1][:]
    for j,c in B[-1].items():
        if j==len(a)-1:continue
        for k,t in enumerate(h[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    assert v[0]==0 and v[1:]==v[:0:-1]
    d=len(v)-2;g=[]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def metric(g):
    if len(g)<3:return 1
    s=(g[0]/g[-1])**(1/(len(g)-1))
    arr=np.array([(v*s**i)/g[0] for i,v in enumerate(g)])
    R=np.roots(arr[::-1])
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
random.seed(352)
pool=[]
for z in range(200):
    r=random.randint(1,12)
    q=random.choice([2,4,8,16,256,1,1,1])
    n=random.randint(r, max(r,18))
    P=base(r,n,q)
    pool.append((P,('base',r,n,q)))
best=2
for z in range(4500):
    P,desc=random.choice(pool)
    k=random.randint(1,10);q=random.choice([2,4,8,16,256,65536])
    m=P[0][-1]+k
    if m<5:continue
    r=random.randint(5,min(m,19))
    T=mix(base(k,k,q),P,r,q)
    g=calc(T)
    try:v=metric(g)
    except OverflowError:continue
    if v<best:
        best=v;arg=(desc,k,q,r)
    if v<0:
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        print("candidate",arg,[(f.degree(),f.count_roots(-sp.oo,0),e) for f,e in p.sqf_list()[1]],flush=True)
        if p.count_roots(-sp.oo,0)<p.degree():print(g);break
    if len(T[0])<50 and random.random()<.12: pool.append((T,(desc,k,q,r)))
print("best",best,arg)
```
