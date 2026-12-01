```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,time,numpy as np
@memo(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def polynomial(r,rows):
    fs=[]
    for i,b in enumerate(rows):
        if i==0:fs.append([1]);continue
        d=r[i];v=[0]*(d+2)
        for j,c in b:
            k=d-r[j];u=(-1)**(k+1)*c
            for z,t in enumerate(fs[j]):
                v[z]+=u*t;v[z+k+1]-=u*t
        for z in range(d):v[z+1]+=v[z]
        fs.append(v[:d+1])
    v=fs[-1][:]
    for j,c in rows[-1]:
        for z,t in enumerate(fs[j]):v[z]+=(-1)**(r[-1]-r[j])*c*t
    d=len(v)-2;g=[]
    assert v[0]==0 and v[1:]==v[:0:-1]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
@memo(None)
def avoid(N,s,a,t,q):
    return sum(G(s,i,q)*G(N-s,t-i,q)*q**((s-i)*(t-i)) for i in range(a,min(s,t)+1))
def GG(n,s,a,r,q,L):
    # rows for unconstrained flats of each dimension, then constrained flats, then whole.
    ranks=list(range(r))+list(range(a,r))+[r]
    rows=[[(t,G(i,t,q)) for t in range(i)] for i in range(r)]
    for j in range(r-a):
        rows.append([(t,G(s+j,t,q)-avoid(s+j,s,a,t,q)) for t in range(a+j)]+[(r+l,G(j,l,q)) for l in range(j)])
    rows.append([(t,G(n,t,q)-L*avoid(n,s,a,t,q)) for t in range(r)]+[(r+l,L*G(n-s,l,q)) for l in range(r-a)])
    assert all(c>=0 for j,c in rows[-1])
    return polynomial(ranks,rows)
def metric(g):
    if len(g)<3:return 1
    d=len(g)-1
    R=np.roots([exp(log(v)+(log(g[0])-log(g[-1]))/d*i-log(g[0])) for i,v in enumerate(g)][::-1])
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
best=2;start=time.monotonic();random.seed(2903)
for it in range(50000):
    r=random.randint(5,21);a=random.randint((r+1)//2,r-1);b=2*a-r
    q=random.choice([2,3,7,16,64,256,1024,65536]);s=a+random.choice([1,1,1,2,3,6])
    n=random.randint(2*s-b,2*s+6)
    mx=max(s,n-s)*(min(s,n-s)-(s-b)+1)
    # try MRD packing and packing bound
    bound=G(n,b+1,q)//G(s,b+1,q)
    L=random.choice([bound,q**mx,q**random.randrange(mx+1),1,bound//2])
    args=n,s,a,r,q,L
    g=GG(*args);v=metric(g)
    if v<best:best=v;arg=args
    if v<0:
        import sympy as sp
        x=sp.Symbol("x");pol=sp.Poly.from_list(g[::-1],x)
        if sum(f.count_roots(-sp.oo,0)*e for f,e in pol.sqf_list()[1])<pol.degree():
            print("candidate",args,"constructible",L<=q**mx,flush=True);break
    if time.monotonic()-start>210:break
print("best",best,arg[:5],it)
```
