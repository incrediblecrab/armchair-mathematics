```python
from math import comb, factorial, log, exp
from functools import lru_cache
from collections import Counter
import numpy as np, random, time

# Free m-cones: add a tip to the base hyperplane, then m independent
# generic points on each line from the tip to a base point.
class Search:
    def __init__(self):
        self.R=[];self.L=[];self.N=[];self.F=[];self.keys={}
    def add(self,r,n,row):
        key=(r,n,tuple(sorted(row.items())))
        if key in self.keys:return self.keys[key]
        i=self.keys[key]=len(self.R)
        self.R.append(r);self.N.append(n);self.L.append(dict(row))
        h=[0]*(r+2)
        for t,c in row.items():
            gap=r-self.R[t];w=c*(-1)**(gap+1)
            for k,v in enumerate(self.F[t]):h[k]+=w*v;h[k+gap+1]-=w*v
        a=0
        for k in range(r+1):a+=h[k];h[k]=a
        self.F.append(h[:-1] if r else [1])
        return i
    def flats(self,i):return {**self.L[i],i:1}
    def uniform(self,r,n):
        I=[]
        for d in range(r+1):
            t=n if d==r else d
            I.append(self.add(d,t,{j:comb(t,k) for k,j in enumerate(I)}))
        return I[-1]
    @lru_cache(None)
    def pg(self,r,q):
        I=[]
        for d in range(r+1):
            c=1;D={}
            for k,j in enumerate(I):
                D[j]=c;c=c*(q**(d-k)-1)//(q**(k+1)-1)
            I.append(self.add(d,(q**d-1)//(q-1),D))
        return I[-1]
    @lru_cache(None)
    def coloops(self,i,b):
        if not b:return i
        c=Counter()
        for j,m in self.flats(i).items():
            for a in range(b+1):
                if (i,b)!=(j,a):c[self.coloops(j,a)]+=m*comb(b,a)
        return self.add(self.R[i]+b,self.N[i]+b,c)
    @lru_cache(None)
    def paths(self,i,k):
        if not k:return {i:1}
        c=Counter()
        for j,m in self.L[i].items():
            if self.R[i]-self.R[j]==1:
                for t,z in self.paths(j,k-1).items():
                    c[t]+=m*(self.N[i]-self.N[j])*z
        return c
    @lru_cache(None)
    def cone(self,i,m,tip):
        if not self.R[i]:return self.uniform(tip,tip)
        c=Counter()
        for j,z in self.flats(i).items():
            if j!=i and (tip or self.R[j]):c[self.cone(j,m,tip)]+=z
            for k in range(self.R[j]+1):
                for t,b in self.paths(j,k).items():
                    assert z*b%factorial(k)==0
                    c[self.coloops(t,k)]+=z*b//factorial(k)*m**k
        return self.add(self.R[i]+1,self.N[i]*(m+1)+tip,c)
    def trunc(self,i,r):
        return self.add(r,self.N[i],{j:c for j,c in self.L[i].items() if self.R[j]<r})
    def gamma(self,i):
        r=self.R[i];h=self.F[i].copy()
        for j,c in self.L[i].items():
            gap=r-self.R[j];w=c*(-1)**gap
            for k,v in enumerate(self.F[j]):h[k+gap]+=w*v
        assert h.pop()==0 and h==h[::-1]
        g=[]
        for k in range((r+1)//2):
            g.append(h[k])
            for a in range(r-2*k):h[k+a]-=g[-1]*comb(r-1-2*k,a)
        return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(631);best=1;ct=0;start=time.time()
for it in range(5000):
    t=Search();r=rr.randint(2,7);base=rr.choice(['U','PG'])
    q=rr.choice([2,4,256,65536]) if base=='PG' else rr.choice([r,r+1,3*r,10000*r])
    i=t.pg(r,q) if base=='PG' else t.uniform(r,q);steps=[]
    for j in range(rr.randint(2,6)):
        m=rr.choice([1,2,4,16,256,65536,2**32]);tip=rr.randrange(2)
        i=t.cone(i,m,tip);steps.append(('cone',m,tip))
        if t.R[i]>3 and rr.random()<.25:
            rnew=rr.randint(2,t.R[i]-1);i=t.trunc(i,rnew);steps.append(('trunc',rnew))
        if t.R[i]>=5:
            g=t.gamma(i);v=score(g);ct+=1
            if v<best:best=v;ex=base,r,q,steps[:],g
            if best<0:break
        if len(t.L[i])>300:break
    for func in [Search.coloops,Search.cone,Search.paths,Search.pg]:func.cache_clear()
    if best<0 or time.time()-start>200:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
