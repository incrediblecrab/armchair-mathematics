```python
from math import comb
from functools import cache
from itertools import product,combinations_with_replacement
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def b(f):
    t,r,p=f
    a=[((),1)]
    for i in range(1,r+1):
        sf=(t,i,p); n=1
        if t=='P': n=G(r,i,p)
        if t=='U' and i<r: sf=('P',i,1); n=comb(p,i)
        if t=='A': n=G(r-1,i-1,p)*p**(r-i)
        a.append(((sf,),n))
    return a
@cache
def rows(fs):
    a=[[0]*(k+1) for k in range(sum(f[1] for f in fs))]
    for ent in product(*(b(f) for f in fs)):
        sub=sum((s for s,c in ent),()); k=sum(f[1] for f in sub)
        if k==len(a):continue
        n=1
        for s,c in ent:n*=c
        for i,v in enumerate(F(sub)):a[k][i]+=n*v
    return a
def calc(fs,r,u):
    h=[0]*(r+u)
    for k,row in enumerate(rows(fs)[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            for j in range(r-k+u):h[i+j]+=v
    return h
@cache
def F(fs):return calc(fs,sum(f[1] for f in fs),1) if fs else (1,)
def gam(h):
    a=h.copy();d=len(a)-1;g=[]
    assert a==a[::-1]
    for i in range(d//2+1):
        g.append(a[i]);v=a[i]
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    return g
def margin(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([v/max(g) for v in reversed(g)])
    if any(roots.imag):return -max(abs(roots.imag)/(abs(roots.real)+1e-100))
    z=np.sort(roots.real);return min(np.diff(z)/abs(z[:-1]))
best={}
fams=[(t,r,p) for t,ps in [('P',[1,2,7,101]),('U',[12,10000]),('A',[2,7,101])] for p in ps for r in range(2,7)] 
for fs in combinations_with_replacement(fams,2):
    for r in range(5,sum(f[1] for f in fs)+1):
        h=calc(fs,r,0);g=gam(h);s=margin(g)
        if s<best.get(r,(2,))[0]:best[r]=(s,fs,g)
        if s<0:print("FAIL",fs,r,h,g);quit()
for r,(s,fs,g) in sorted(best.items()):print(r,s,fs)
```


