```python
# Full gain expansions of graphs (restrictions of Dowling geometries),
# with a coordinate point at each vertex. Flats are gain-labeled connected
# partitions off a zero set; quotient graphs need not have the same shape.
from functools import lru_cache as memo
from math import comb,log
import numpy as np,sympy as sp,random,time
@memo(None)
def parts(n):
    if not n:return ((0,()),)
    b=1<<(n-1);out=[]
    for z,P in parts(n-1):
        out.extend([(z|b,P),(z,P+(b,))])
        for i in range(len(P)):out.append((z,P[:i]+(P[i]|b,)+P[i+1:]))
    return tuple(out)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@memo(None)
def L(G):
    n=len(G);N=1<<n
    nb=[0]*N;connected=[False]*N
    for s in range(1,N):
        b=s&-s;nb[s]=G[b.bit_length()-1]|nb[s-b]
        a=b
        while (v:=a|(nb[a]&s))!=a:a=v
        connected[s]=a==s
    D={}
    for z,P in parts(n):
        k=len(P)
        if not 0<k<n or not all(connected[s] for s in P):continue
        X=tuple(sum(1<<j for j,t in enumerate(P) if s!=t and nb[s]&t) for s in P)
        key=X,n-z.bit_count()-k
        D[key]=D.get(key,0)+1
    return tuple((X,i,v) for (X,i),v in D.items())
@memo(None)
def H(G,q):
    r=len(G);A=[(-1)**(r+1)*v for v in g(r-1)]
    for V,i,v in L(G):
        j=r-len(V);v*=q**i*(-1)**(j+1)
        for k,b in enumerate(g(j)):
            for l,e in enumerate(H(V,q)):A[k+l]+=v*b*e
    return tuple(A)
start=time.time();rng=random.Random(277);best=(100,None);N=0
for it in range(1400):
    r=rng.choices([5,6,7,8,9],weights=[10,20,20,8,1])[0]
    p=rng.random();G=[0]*r
    for i in range(r):
        for j in range(i):
            if rng.random()<p:G[i]|=1<<j;G[j]|=1<<i
    G=tuple(G)
    for q in (1,2,7,101,100003):
        a=H(G,q);d=len(a)-1;s=(a[0]/a[-1])**(1/d);N+=1
        R=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
        if max(abs(x.imag) for x in R)>1e-8:
            f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
            if sum(m for _,m in f.intervals())<d:
                print('FOUND',G,q,a,f.intervals());raise SystemExit
        R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
        if sep<best[0]:best=sep,(G,q)
    if it%100==99:L.cache_clear();H.cache_clear()
    if time.time()-start>95:break
print(N,best,round(time.time()-start,1))
```
