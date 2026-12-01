```python
import numpy as np, sympy as sp, random, time
from functools import lru_cache
from math import comb
@lru_cache(None)
def ctab(r):
    ind=[]; masks=[]; pw=[]; ok=[]
    for S in range(1<<r):
        seq=[j+1 for j in range(r) if S>>j&1]
        for i in range(len(seq)+1):
            ranks=seq[:i]+[j-1 for j in seq[i:]]
            mask=sum(1<<(j-1) for j in set(ranks) if 0<j<r)
            ind.append(S); masks.append(mask);pw.append(seq[i-1] if i else 0)
            ok.append(int(0 not in ranks))
    ind=np.array(ind)
    return np.array(masks),np.array(pw),np.array(ok),np.flatnonzero(np.r_[True,ind[1:]!=ind[:-1]])
def cone(f,r,q,vertex):
    m,p,o,ix=ctab(r)
    v=f[m]*np.array([q**i for i in range(r+1)],dtype=object)[p]
    if not vertex:v*=o
    return np.add.reduceat(v,ix)
def unif(r,n):
    f=np.array([1]*(1<<(r-1)),dtype=object)
    for s in range(1,len(f)):
        j=s.bit_length();t=s^(1<<(j-1))
        f[s]=f[t]*comb(n-t.bit_length(),j-t.bit_length())
    return f
@lru_cache(None)
def stable(r):
    s=[i for i in range(1<<(r-2)) if not i&(i<<1)]
    return [np.array([((1<<(r-1))-1)^i for i in s if i.bit_count()==k],dtype=int) for k in range((r-1)//2+1)]
def gamma(f,r):
    h=f.copy()
    for j in range(r-1):
        a=h.reshape(-1,2,1<<j);a[:,1]-=a[:,0]
    return [sum(h[s]) for s in stable(r)]
def roots(g):
    sc=(g[0]/g[-1])**(1/(len(g)-1))
    return np.sort(np.roots([z/g[0]*sc**i for i,z in enumerate(g)][::-1]))
random.seed(47); start=time.time();best=(10000,None);seen=0
for it in range(6000):
    r=random.randint(1,5);n=r+random.choice([0,2,7,100,10000])
    f=unif(r,n);desc=[('U',r,n)]
    for j in range(random.randint(4,13)):
        if r>=3 and (random.random()<0.20 or r>10):
            r-=1; f=f[:1<<(r-1)];desc.append('T')
        else:
            q=random.choice([1,2,3,7,16,101,1024,65536])
            v=1 if q==1 else random.randrange(2)
            f=cone(f,r,q,v);r+=1;desc.append((q,v))
        if r<5:continue
        g=gamma(f,r);rr=roots(g);seen+=1
        if max(abs(rr.imag))>0.000001:
            p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
            if p.count_roots(-sp.oo,0)!=p.degree():
                print("FOUND",r,desc,g,flush=True);break
        else:
            sep=min(np.diff(rr)/abs(rr[1:]))
            if sep<best[0]: best=(sep,(r,desc[:],g))
    else:
        if time.time()-start>175:break
        continue
    break
print(it,seen,'closest',best)
```
