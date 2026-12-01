```python
from math import comb, log, exp
from functools import cache
from collections import Counter
import numpy as np, random, time
random.seed(7309)
R=[0]; N=[0]; sub=[{}]; F=[(1,)]; H=[(1,)]; tab={():0}
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def make(c):
    key=tuple(sorted((i,m) for i,m in c.items() if m))
    if key in tab:return tab[key]
    r=1+max(R[i] for i,m in key);f=[0]*(1+r//2);h=[0]*(1+(r-1)//2)
    for i,m in key:
        d=r-R[i];w=m*(-1)**(d+1)
        for k,b in enumerate(F[i]):
            for j,z in enumerate(Z(d)):f[k+j]+=w*b*z
            for j,z in enumerate(Z(d-1)):h[k+j]+=w*b*z
    idx=len(R);sub.append(dict(key));R.append(r);N.append(1 if r==1 else sum(m for i,m in key if R[i]==1))
    F.append(tuple(f));H.append(tuple(h));tab[key]=idx
    return idx
@cache
def cone(i,q):
    c=Counter({j:m*q**R[j] for j,m in sub[i].items()});c[i]=q**R[i]
    for j,m in sub[i].items():c[cone(j,q)]+=m
    return make(c)
@cache
def coloops(i,k):
    return coloops(cone(i,1),k-1) if k else i
@cache
def span(i):
    # For every lower flat T, count independent sets modulo T spanning i/T.
    c=Counter()
    for j,m in sub[i].items():
        if R[j]!=R[i]-1:continue
        for t,v in span(j).items():c[t]+=m*(N[i]-N[j])*v
    for t in c:
        c[t],rem=divmod(c[t],R[i]-R[t]);assert not rem
    c[i]=1
    return c
@cache
def lift(i,q,e):
    if not e:return cone(i,q)
    c=Counter()
    for j,m in [(i,1),*sub[i].items()]:
        if j!=i:c[lift(j,q,e)]+=m
        for t,v in span(j).items():
            k=R[j]-R[t]
            c[coloops(t,k)]+=m*v*q**R[t]*e**k
    return make(c)
@cache
def pg(r,q):return cone(pg(r-1,q),q) if r else 0
def trunc(i,k):
    return make({j:m for j,m in sub[i].items() if R[j]<k}) if R[i]>k else i
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);start=time.monotonic()
for it in range(2000):
    a=random.randint(2,7);q=2**random.choice([1,3,8,16,32]);i=pg(a,q);desc=[('PG',a,q)]
    for j in range(random.randint(1,5)):
        Q=q if j==0 else 1
        e=random.choice([0,1,2,7,q//2,q,q**2,10**8])
        i=lift(i,Q,e);desc.append(('lift',Q,e))
        if R[i]>=5:
            for k in range(max(5,R[i]-2),R[i]+1):
                g=H[trunc(i,k)];s=score(g)
                if s<best[0]:best=s,desc[:],k
                if s<0:print("candidate",it,best,g,flush=True);raise SystemExit
        if random.random()<.2 and R[i]>4:i=trunc(i,R[i]-1);desc.append('tr')
    if len(R)>90000 or time.monotonic()-start>200:break
print("mixed lifts:",it+1,"sequences;",len(R),"types. Best:",best)
```
