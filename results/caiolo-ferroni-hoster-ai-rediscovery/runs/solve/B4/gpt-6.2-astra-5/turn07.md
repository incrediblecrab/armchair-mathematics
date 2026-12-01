```python
from math import comb,prod
from functools import lru_cache as C
import numpy as np, sympy as sp, random, time
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def table(a,b):
    A=[];B=[];D=[];E=[];GB=[];ix=[];gg={};r=a+b
    def mask(s,n):
        return sum(1<<(j-1) for j in set(s) if 0<j<n)
    for S in range(1<<(r-1)):
        ix.append(len(A))
        pos=[0]+[k for k in range(1,r) if S>>(k-1)&1]+[r]
        def visit(t,k,ds,js):
            if t==len(pos)-1:
                start=next(z for z,j in enumerate(js) if j)
                nex=tuple((a-d,l-d) for d,l in zip(ds[start-1:],ds[start:]) if l>d)
                if nex not in gg:gg[nex]=len(gg)
                A.append(mask(ds,a));D.append(mask(ds[:start],a));B.append(mask(js,b))
                E.append(sum(j*(l-d) for j,d,l in zip(js,ds,ds[1:])))
                GB.append(gg[nex]);return
            for z in range(max(0,a-k-(r-pos[t+1])),min(a-k,pos[t+1]-pos[t])+1):
                visit(t+1,k+z,ds+[k+z],js+[pos[t+1]-k-z])
        visit(0,0,[0],[0])
    return tuple(np.array(s,dtype=int) for s in (A,B,D,E,GB,ix))+(tuple(gg),)
@C(None)
def weights(a,b,q):
    A,B,D,E,GB,ix,gg=table(a,b)
    return np.array([q**i for i in range(a*b+1)],dtype=object)[E]*np.array([prod(ga(n,j,q) for n,j in G) for G in gg],dtype=object)[GB]
def mix(f,h,q):
    a=len(f).bit_length(); b=len(h).bit_length()
    A,B,D,E,GB,ix,gg=table(a,b)
    v=(f[D]*weights(a,b,q) if q else f[A])*h[B]
    return np.add.reduceat(v,ix)
@C(None)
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
random.seed(642);start=time.time();best=(10000,None)
def make(r,e):
    if r==1 or random.random()<.20:
        n=random.choice([r,r+1,max(r,2**e+1),max(r,2**random.randint(1,e)+1)])
        return unif(r,n),('U',r,n)
    a=random.randint(1,r-1)
    d=random.choice([d for d in range(1,e+1) if e%d==0]+[e,e])
    q=random.choice([2**d,2**d,2**d,0,0])
    f,F=make(a,d if q else e);h,H=make(r-a,d if q else e)
    return mix(f,h,q),(q,F,H)
for i in range(290000):
    r=random.randint(5,9)
    f,word=make(r,random.choice([1,2,3,4,6,8,12,16,24,32]));g=gamma(f,r);rr=roots(g)
    if max(abs(rr.imag))>0.000001:
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print('FOUND',r,word,g,flush=True);break
    else:
        sep=min(np.diff(rr)/abs(rr[1:]))
        if sep<best[0]:best=(sep,(r,word,g))
    if time.time()-start>175:break
print(i,round(time.time()-start,1),best)
```

