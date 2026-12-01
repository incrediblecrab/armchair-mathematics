```python
from math import comb
from functools import lru_cache
import random, numpy as np
rng=random.Random(6531)

@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Compress bottom-interval types by identical rows of proper-flat multiplicities.
class Types:
    def __init__(self): self.R=[];self.L=[];self.F=[];self.memo={};self.g={}
    def add(self,r,counts):
        row=tuple(sorted((i,c) for i,c in counts.items() if c))
        key=r,row
        if key in self.memo:return self.memo[key]
        i=len(self.R);self.memo[key]=i;self.R.append(r);self.L.append(dict(row))
        d=[0]*(r+2)
        for j,c in row:
            gap=r-self.R[j];c*=(-1)**(gap+1)
            for k,v in enumerate(self.F[j]):
                d[k]+=c*v;d[k+gap+1]-=c*v
        if r:
            f=[];s=0
            for v in d[:-1]:s+=v;f.append(s)
        else:f=[1]
        self.F.append(f);return i
    def flats(self,i):return {**self.L[i],i:1}
    def uniform(self,r,n):
        I=[]
        for d in range(r+1):
            I.append(self.add(d,{j:comb(n if d==r else d,a) for a,j in enumerate(I)}))
        return I[-1]
    def trunc(self,i,r):return self.add(r,{j:c for j,c in self.L[i].items() if self.R[j]<r})
    @lru_cache(None)
    def cone(self,i,l,q):
        if l==0:return i
        counts={};r=self.R[i]
        for j,c in self.flats(i).items():
            for a in range(l+1):
                if a==l and j==i:continue
                k=self.cone(j,a,q)
                counts[k]=counts.get(k,0)+c*ga(l,a,q)*q**((l-a)*self.R[j])
        return self.add(r+l,counts)
    @lru_cache(None)
    def product(self,i,j,r):
        counts={}
        for a,c in self.flats(i).items():
            for b,d in self.flats(j).items():
                s=self.R[a]+self.R[b]
                if s>=r:continue
                if not self.R[a]:k=b
                elif not self.R[b]:k=a
                else:k=self.product(min(a,b),max(a,b),s)
                counts[k]=counts.get(k,0)+c*d
        return self.add(r,counts)
    def gamma(self,i):
        if i in self.g:return self.g[i]
        r=self.R[i];h=self.F[i].copy()
        for j,c in self.L[i].items():
            gap=r-self.R[j];c*=(-1)**gap
            for k,v in enumerate(self.F[j]):h[k+gap]+=v*c
        assert h.pop()==0 and h==h[::-1]
        g=[]
        for k in range((r+1)//2):
            g.append(h[k])
            for j in range(r-2*k):h[j+k]-=g[-1]*comb(r-1-2*k,j)
        self.g[i]=g
        return g
def score(g):
    if len(g)<3:return 1.
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=np.roots([(v/g[0])*scale**k for k,v in enumerate(g)][::-1])
    if max(abs(z.imag)/abs(z) for z in w)>1e-6:return -1
    a=sorted(-z.real for z in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
best=(1,None);ct=0
for batch in range(35):
    t=Types();base=t.uniform(0,0);bank=[]
    for it in range(100):
        if not bank or rng.random()<0.22:
            r=rng.randint(1,7); n=rng.choice([r,r+1,2*r,20*r,10000*r])
            i=t.uniform(r,n);desc=f'U({r},{n})';exp=1
        else:i,desc,exp=rng.choice(bank)
        op=rng.randrange(4)
        if op==0 and t.R[i]>2:
            cap=rng.randint(2,t.R[i]-1);i=t.trunc(i,cap);desc=f'T{cap}({desc})'
        elif op==1 and bank:
            j,s,e=rng.choice(bank)
            if len(t.L[i])*len(t.L[j])>1300:continue
            cap=rng.randint(min(5,t.R[i]+t.R[j]),min(15,t.R[i]+t.R[j]))
            i=t.product(i,j,cap);desc=f'T{cap}({desc}+{s})';exp=max(e,exp)
        elif t.R[i]<15 and len(t.L[i])<60:
            l=rng.randint(1,min(15-t.R[i],7))
            exp=rng.choice([e for e in [1,2,4,8,16,32] if e>=exp])
            q=2**exp;i=t.cone(i,l,q);desc=f'C{l},{q}({desc})'
        if len(desc)<180 and len(t.L[i])<115:bank.append((i,desc,exp))
        if t.R[i]<5:continue
        g=t.gamma(i);s=score(g);ct+=1
        if s<best[0]: best=s,(desc,g)
        if s<0:break
    if best[0]<0:break
    Types.cone.cache_clear();Types.product.cache_clear()
print("tested",ct,"closest",best)
```
