```python
from math import comb,log,exp
from functools import cache
from collections import Counter
import numpy as np, random
random.seed(713)
# Index flat types by their complete histograms of proper lower interval types.
subs=[{}]; R=[0]; FF=[(1,)]; HH=[(1,)]; tab={():0}
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def make(c):
    key=tuple(sorted((i,m) for i,m in c.items() if m))
    if key in tab:return tab[key]
    r=1+max(R[i] for i,m in key); f=[0]*(1+r//2);h=[0]*(1+(r-1)//2)
    for i,m in key:
        d=r-R[i];w=m*(-1)**(d+1)
        for k,b in enumerate(FF[i]):
            for j,z in enumerate(Z(d)):f[k+j]+=w*b*z
            for j,z in enumerate(Z(d-1)):h[k+j]+=w*b*z
    idx=len(R);subs.append(dict(key));R.append(r);FF.append(tuple(f));HH.append(tuple(h));tab[key]=idx
    return idx
@cache
def cone(i,q):
    # Lifts (v,a), all a in F_q, together with the vertex (0,1).
    c=Counter({j:m*q**R[j] for j,m in subs[i].items()});c[i]=q**R[i]
    for j,m in subs[i].items():c[cone(j,q)]+=m
    return make(c)
@cache
def trunc(i,k):
    if k==0:return 0
    if k>=R[i]:return i
    return make({j:m for j,m in subs[i].items() if R[j]<k})
@cache
def boo(j):return cone(boo(j-1),1) if j else 0
def unif(r,n):return make({boo(j):comb(n,j) for j in range(r)})
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,); feas=(2,)
for it in range(2000):
    a=random.randint(2,5);n=random.choice([a,8,17,65]);i=unif(a,n);desc=[(a,n)]
    fieldexp=0;ok=True
    for j in range(random.randint(3,8)):
        e=random.choice([0,1,2,4,8,16,32])
        if e and (e<fieldexp or n>a and n>2**e+1):ok=False
        fieldexp=max(fieldexp,e)
        i=cone(i,2**e);desc.append(e)
        if R[i]>=5:
            for k in range(max(5,R[i]-2),R[i]+1):
                g=HH[trunc(i,k)];s=score(g)
                if s<best[0]:best=s,desc[:],k
                if ok and s<feas[0]:feas=s,desc[:],k
                if s<0:print("candidate",it,desc,k,ok,g,flush=True);raise SystemExit
        if random.random()<.14 and R[i]>3:i=trunc(i,R[i]-1);desc.append('tr')
    if len(R)>150000:break
print("searched",it+1,"sequences;",len(R),"types. Best relaxed, feasible:",best,feas)
```
