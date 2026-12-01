```python
from math import comb, prod
from functools import lru_cache as cache
import numpy as np
from itertools import product, combinations
# Self-contained setup, also saved for subsequent runs.
src = '''
from math import comb, prod
from functools import lru_cache
import numpy as np
from itertools import product, combinations
types=[]; typeidx={}
def typ(r,c):
    key=(r,tuple(sorted((k,v) for k,v in c.items() if v)))
    if key not in typeidx:
        typeidx[key]=len(types);types.append(key)
    return typeidx[key]
pt=typ(0,{})
@lru_cache(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def pg(r,q):
    return typ(r,{pg(j,q):ga(r,j,q) for j in range(r)})
@lru_cache(None)
def ag(r,q):
    if r==0:return pt
    return typ(r,{pt:1, **{ag(j,q):q**(r-j)*ga(r-1,j-1,q) for j in range(1,r)}})
def low(t):return types[t][1]+((t,1),)
@lru_cache(None)
def ds(a,b):
    if a==pt:return b
    if b==pt:return a
    if a>b:return ds(b,a)
    c={}
    for i,ni in low(a):
        for j,nj in low(b):
            if i==a and j==b:continue
            k=ds(i,j);c[k]=c.get(k,0)+ni*nj
    return typ(types[a][0]+types[b][0],c)
@lru_cache(None)
def tr(a,k):
    return a if types[a][0]<=k else typ(k,{i:v for i,v in types[a][1] if types[i][0]<k})
@lru_cache(None)
def un(r,n):
    if not r:return pt
    return typ(r,{pg(j,1):comb(n,j) for j in range(r)})
@lru_cache(None)
def FH(t):
    r,counts=types[t]
    if not r:return (1,), (1,)
    f=[0]*(r+1);h=[0]*(r+1)
    for i,v in counts:
        d=r-types[i][0];s=v*(-1)**(1+d)
        for k,a in enumerate(FH(i)[0]):
            h[k+d]-=s*a
            for j in range(d+1):f[k+j]+=s*a
    return tuple(f),tuple((a+b) for a,b in zip(f,h))[:-1]
def gam(h):
    d=len(h)-1;a=list(h);out=[]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return out
def gap(g):
    if len(g)<3:return 1
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([a/max(g) for a in reversed(g)])
    if any(abs(v.imag)>1e-6*abs(v) for v in roots):return -1
    rs=sorted(abs(z.real) for z in roots)
    return min(1-a/b for a,b in zip(rs,rs[1:]))
'''
open('dualbase.py','w').write(src)
exec(src)
best=(2,None)
for r in (5,6,7,8,9,10):
    for q in (2,11,101,1009):
        for a,b in product(range(2,r+1),repeat=2):
            if a+b<r:continue
            for other,param in [('pg',q),('pg',2),('un',b),('un',q),('un',q*q)]:
                if other=='un' and param<b:continue
                t=tr(ds(pg(a,q),pg(b,param) if other=='pg' else un(b,param)),r)
                g=gam(FH(t)[1]);v=gap(g);name=(r,q,a,b,other,param)
                if v<best[0]:best=v,name
                if v<0:
                    print('HIT',name,g);raise SystemExit
    print(r,best,flush=True)
```

