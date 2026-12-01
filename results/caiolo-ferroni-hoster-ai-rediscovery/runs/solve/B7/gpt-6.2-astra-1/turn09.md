```python
from math import comb,log
from functools import cache
from collections import Counter
import numpy as np, random, time

def one(ops):
    R=[0];D=[()];ids={():0}
    def add(cc):
        k=tuple(sorted(cc.items()))
        if k not in ids:
            ids[k]=len(R);R.append(1+max(R[j] for j,n in k));D.append(k)
        return ids[k]
    @cache
    def cone(i,q):
        c=Counter({i:q**R[i]})
        for j,n in D[i]:
            c[j]+=n*q**R[j];c[cone(j,q)]+=n
        return add(c)
    @cache
    def boo(r):
        return 0 if not r else cone(boo(r-1),1)
    def tr(i,k):
        return i if R[i]==k else add({j:n for j,n in D[i] if R[j]<k})
    @cache
    def fr(i,k,n):
        # rank k truncation of i plus n freely independent points
        if not n:return tr(i,k)
        if not i:return add({boo(j):comb(n,j) for j in range(k)})
        c=Counter()
        for j,m in D[i]+((i,1),):
            for t in range(min(n,k-1-R[j])+1):
                a=j
                for _ in range(t):a=cone(a,1)
                c[a]+=m*comb(n,t)
        return add(c)
    @cache
    def fh(i):
        if not i:return (1,),(1,)
        r=R[i]; f=[0]*(r+2);h=[0]*(r+1)
        for j,n in D[i]:
            d=r-R[j]; s=(-1)**(d+1)*n
            for k,v in enumerate(fh(j)[0]):
                v*=s;f[k]+=v;f[k+d+1]-=v;h[k+d]-=v
        for k in range(1,r+1):f[k]+=f[k-1]
        h=tuple(h[k]+f[k] for k in range(r))
        assert h==h[::-1]
        return tuple(f[:r+1]),h
    i=0
    for op,args in ops:
        if op=='c':i=cone(i,args)
        else:i=fr(i,*args)
    h=fh(i)[1]
    d=len(h)-1;g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    return g,h
def quality(g):
    z=[log(v) for v in g];a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    rr=np.roots(np.exp(np.array(z[::-1])-max(z)))
    if any(v.imag!=0 or v.real>=0 for v in rr):return 0.
    rs=sorted(-rr.real);return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
rng=random.Random(301);start=time.monotonic();best={};n=0
for it in range(1500):
    rfinal=rng.randint(5,12);k=rng.randint(1,rfinal-2)
    ops=[('f',(k,rng.choice([k,k+2,k+20,2**16,2**32])))]
    exp=1
    while k<rfinal:
        if rng.random()<.30:
            j=rng.randint(k,min(rfinal,k+3));nadd=max(j-k,rng.choice([1,4,512,2**32]))
            ops.append(('f',(j,nadd)));k=j
        else:
            exp=min(64,exp*rng.choice([1,1,2,4,8]));q=rng.choice([1,2**exp,2**exp])
            ops.append(('c',q));k+=1
    g,h=one(ops);v=quality(g);n+=1
    if not v:print('candidate',ops,g,h,flush=True);break
    if v<best.get(k,(2,))[0]:best[k]=(v,ops)
    if time.monotonic()-start>160:break
print('tested',n,'best',sorted(best.items()))
```
