```python
from math import comb,prod
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp, random, time
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
# f=(type,r,q), with uniform represented by ground-set size q.
@C(None)
def dat(f):
    t,r,q=f
    if t=='P':
        w=[ga(r,j,q) for j in range(r+1)]
        a=[0]+[ga(r-1,j-1,q) for j in range(1,r+1)]
        m=[q**comb(r-j,2) for j in range(r+1)]
    elif t=='A':
        a=[0]+[ga(r-1,j-1,q) for j in range(1,r+1)]
        w=[1]+[a[j]*q**(r-j) for j in range(1,r+1)]
        m=[prod(q**i-1 for i in range(1,r))]+[q**comb(r-j,2) for j in range(1,r+1)]
    else:
        w=[comb(q,j) for j in range(r)]+[1]
        a=[0]+[comb(q-1,j-1) for j in range(1,r)]+[1]
        m=[comb(q-j-1,r-j-1) for j in range(r)]+[1]
    sub=[(t,j,q) if t!='U' or j==r else ('P',j,1) for j in range(r+1)]
    return w,a,m,sub
@C(None)
def ht(mode,fs):
    n=sum(f[1] for f in fs)-(len(fs)-1 if mode else 0)
    if n==0:return (1,)
    h=[0]*n
    data=[dat(f) for f in fs]
    for v in product(*(range(f[1]+1) for f in fs)):
        u=[d[3][j] for j,d in zip(v,data)];mu=prod(d[2][j] for j,d in zip(v,data))
        for p in (range(2) if mode else range(1)):
            k=sum(v)-p*(len(fs)-1);d=n-k
            if (k and d<2) or k<0:continue
            cnt=prod((b[1][j] if p else b[0][j]-mode*b[1][j]) for j,b in zip(v,data))
            if not cnt:continue
            z=cnt*mu
            if k==0:h[0]=z
            ss=tuple(sorted(f for f in u if f[1]>p))
            a=ht(int(p and len(ss)>1),ss) if ss else (1,)
            for i,val in enumerate(a):
                for b in range(1,d):h[b+i]+=z*val
    assert h==h[::-1],(mode,fs,h)
    return tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g
random.seed(542);start=time.time();best=(10000,None)
for i in range(15000):
    fs=[]
    for j in range(random.randint(2,5)):
        t=random.choice('PAU');r=random.randint(2,5);q=random.choice([2,4,19,64,251,4096,65536]) if t!='U' else r+random.choice([1,5,21,501,65535])
        fs.append((t,r,q))
    fs=tuple(sorted(fs))
    if sum(f[1]-1 for f in fs)>13:continue
    h=ht(1,fs);g=gamma(h);n=len(g)-1
    if n<2:continue
    sc=(g[0]/g[-1])**(1/n)
    rr=np.sort(np.roots([z/g[0]*sc**j for j,z in enumerate(g)][::-1]))
    if max(abs(rr.imag))>0.000001:
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print('FOUND',fs,h,g,flush=True);break
    else:
        sep=min(np.diff(rr)/abs(rr[1:]))
        if sep<best[0]:best=(sep,(fs,g))
    if i%400==0:ht.cache_clear()
    if time.time()-start>160:break
print(i,round(time.time()-start,1),best)
```
