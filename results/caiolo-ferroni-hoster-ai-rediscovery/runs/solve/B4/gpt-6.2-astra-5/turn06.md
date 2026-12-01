```python
from math import comb
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp, random, time
@C(None)
def binq(n,j,q):
    if j==0 or j==n:return 1
    return binq(n-1,j-1,q)+q**j*binq(n-1,j,q)
@C(None)
def structure(a,b):
    # a = kernel rank; b = projection rank.
    A=[];B=[];D=[];E=[];GB=[];ix=[];gg={};r=a+b
    def mask(s,n):
        return sum(1<<(j-1) for j in set(s) if 0<j<n)
    for S in range(1<<(r-1)):
        ix.append(len(A))
        pos=[0]+[k for k in range(1,r) if S>>(k-1)&1]+[r]
        gaps=np.diff(pos).tolist()
        def visit(t,k,ds,js):
            if t==len(gaps):
                start=next(z for z,j in enumerate(js) if j)
                u=ds[start-1]
                nex=tuple((a-d,l-d) for d,l in zip(ds[start-1:],ds[start:]) if l>d)
                if nex not in gg:gg[nex]=len(gg)
                A.append(mask(ds,a));D.append(mask(ds[:start],a));B.append(mask(js,b))
                E.append(sum(j*(l-d) for j,d,l in zip(js,ds,ds[1:])))
                GB.append(gg[nex]);return
            for z in range(max(0,a-k-(r-pos[t+1])),min(a-k,gaps[t])+1):
                visit(t+1,k+z,ds+[k+z],js+[pos[t+1]-k-z])
        visit(0,0,[0],[0])
    return tuple(np.array(s,dtype=int) for s in (A,B,D,E,GB,ix))+(tuple(gg),)
@C(None)
def weights(a,b,q):
    from math import prod
    A,B,D,E,GB,ix,gg=structure(a,b)
    return np.array([q**i for i in range(a*b+1)],dtype=object)[E]*np.array([prod(binq(n,j,q) for n,j in G) for G in gg],dtype=object)[GB]
def mix(f,h,q):
    a=len(f).bit_length(); b=len(h).bit_length()
    A,B,D,E,GB,ix,gg=structure(a,b)
    v=(f[D]*weights(a,b,q) if q else f[A])*h[B]
    return np.add.reduceat(v,ix)
def unif(r,n):
    f=np.array([1]*(1<<(r-1)),dtype=object)
    for s in range(1,len(f)):
        j=s.bit_length();t=s^(1<<(j-1))
        f[s]=f[t]*comb(n-t.bit_length(),j-t.bit_length())
    return f
@C(None)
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
random.seed(641);start=time.time();best=(10000,None)
def make(r):
    if r==1 or random.random()<.17:
        n=r+random.choice([0,2,5,21,1023,65535])
        return unif(r,n),('U',r,n)
    if r<8 and random.random()<.08:
        f,word=make(r+1)
        return f[:1<<(r-1)],('T',word)
    a=random.randint(1,r-1)
    f,F=make(a);h,H=make(r-a)
    q=random.choice([0,0,2,4,16,128,1024,65536])
    return mix(f,h,q),(q,F,H)
for i in range(70000):
    r=random.randint(5,9)
    f,word=make(r);g=gamma(f,r);rr=roots(g)
    if max(abs(rr.imag))>0.000001:
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print('CANDIDATE',r,word,g,flush=True);break
    else:
        sep=min(np.diff(rr)/abs(rr[1:]))
        if sep<best[0]:best=(sep,(r,word,g))
    if time.time()-start>200:break
print(i,round(time.time()-start,1),best)
```
