```python
from pathlib import Path
import os, sys
print("helper present:", Path("searchchow.py").exists(), flush=True)
if Path("searchchow.py").exists():
    exec(Path("searchchow.py").read_text())
else:
    from math import comb
    from functools import lru_cache
    import numpy as np
    def gamma(h):
        a=list(h); d=len(h)-1; g=[]
        for i in range(d//2+1):
            g.append(a[i])
            for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
        assert not any(a)
        return tuple(g)
src = r'''
from math import comb
from functools import lru_cache
from itertools import product
import numpy as np
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
# A component is (type, rank, parameter).  U uniform, P projective, A affine.
@lru_cache(None)
def splits(p):
    t,d,n=p
    row=[(1,(),(p,))]
    for j in range(1,d):
        if t=='U': row.append((comb(n,j),(('U',j,j),),(('U',d-j,n-j),)))
        elif t=='P': row.append((gauss(d,j,n),(('P',j,n),),(('P',d-j,n),)))
        elif t=='A':row.append((n**(d-j)*gauss(d-1,j-1,n),(('A',j,n),),(('P',d-j,n),)))
    return tuple(row+[(1,(p,),())])
@lru_cache(None)
def basicmu(p):
    t,d,q=p
    if t=='U': return comb(q-1,d-1)
    if t=='P': return q**comb(d,2)
    if t=='A':
        z=1
        for i in range(1,d):z*=q**i-1
        return z
def norm(parts):
    b=0;l=[]
    for t,d,n in parts:
        if d==1 or (t=='U' and d==n):b+=d
        else:l.append((t,d,n))
    if b:l.append(('U',b,b))
    return tuple(sorted(l))
@lru_cache(None)
def whit(p):
    return tuple(c*(basicmu(low[0]) if low else 1) for c,low,hi in splits(p))
@lru_cache(None)
def mu(parts,r):
    if r==sum(d for t,d,n in parts):
        from math import prod
        return prod(map(basicmu,parts))
    vals=[1]+[0]*(r-1)
    for p in parts:
        row=whit(p)
        vals=[sum(vals[i-j]*row[j] for j in range(min(i,len(row)-1)+1)) for i in range(r)]
    return sum(vals[i]*(-1)**(r-1-i) for i in range(r))
@lru_cache(None)
def chow(parts,r):
    if r<2:return (1,)
    ans=[mu(parts,r)]+[0]*(r-1)
    for js in product(*(range(min(d,r-2)+1) for t,d,n in parts)):
        k=sum(js)
        if k>r-2:continue
        lo=[];hi=[];cnt=1
        for p,j in zip(parts,js):
            c,l,h=splits(p)[j];cnt*=c;lo+=l;hi+=h
        h=chow(norm(lo),k); v=cnt*mu(norm(hi),r-k)
        for i,a in enumerate(h):
            for j in range(1,r-k):ans[i+j]+=a*v
    return tuple(ans)
def gap(g):
    if len(g)<3:return 1e5
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    z=np.roots([c/g[0]*scale**i for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/(abs(z)+1e-200))>1e-6:return -1
    z=sorted(z.real);return min(a/b-1 for a,b in zip(z,z[1:]))
'''
Path('geochow.py').write_text(src); exec(src)
import random,time
rng=random.Random(631);best=1e5;t0=time.monotonic()
for it in range(3500):
    ps=[]
    for j in range(rng.choice([1,2,2,2,3])):
        d=rng.randrange(2,9); t=rng.choice('PPAUU')
        n=rng.choice([2,4,8,31,256]) if t!='U' else d+rng.choice([0,2,7,30,300,10000000])
        ps.append((t,d,n))
    R=sum(p[1] for p in ps)
    if R<5:continue
    r=rng.randint(5,min(14,R))
    ps=norm(ps);h=chow(ps,r);g=gamma(h);v=gap(g)
    if v<best:best,rec=v,(ps,r,g)
    if v<0:break
print("minimum relative gap:",best,rec,"seconds",time.monotonic()-t0)
```
