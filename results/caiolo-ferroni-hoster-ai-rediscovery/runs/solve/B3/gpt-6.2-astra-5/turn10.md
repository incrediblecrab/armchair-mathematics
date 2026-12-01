```python
from functools import lru_cache as memo
from math import comb, log, exp
import numpy as np
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
def calc(r,aug,terms):
    if not r:return (1,)
    g=[0]*((r-1+aug)//2+1)
    for j,f,b in terms:
        n=f*(-1)**(r-j+1)
        for u,x in enumerate(b):
            for v,y in enumerate(C(r-j-1+aug)):g[u+v]+=n*x*y
    return tuple(g)
@memo(None)
def D(m,h,q):
    return calc(m+h,1,((i+j,Q(m,i,q)*comb(h,j),D(i,j,q)) for i in range(m+1) for j in range(h+1) if i+j<m+h))
@memo(None)
def span(b,j,p):
    return sum((-1)**(b-i)*p**comb(b-i,2)*Q(b,i,p)*comb((p**i-1)//(p-1),j) for i in range(b+1))
@memo(None)
def N(margin,s,p,j):
    return sum(Q(s,b,p)*span(b,j,p) for b in range(max(0,j-margin+1),min(j,s)+1))
@memo(None)
def G(m,q,s,p,r,a):
    T=[]
    for d in range(min(r,m)):
        for j in range(r-d):
            n=N(m-d,s,p,j)
            if n:T.append((d+j,Q(m,d,q)*n,D(d,j,q)))
    for b in range(min(s+1,r-m)):
        T.append((m+b,Q(s,b,p),G(m,q,b,p,m+b,1)))
    return calc(r,a,T)
def score(g):
    a=np.array([log(n) for n in g]);a-=np.linspace(a[0],a[-1],len(a))
    a=np.exp(a-max(a));v=np.roots(a[::-1]);w=np.roots(a)
    roots=sorted([z for z in v if abs(z)<=1]+[1/z for z in w if abs(z)<1],key=abs)
    if len(roots)!=len(g)-1 or max(abs(z.imag)/(abs(z.real)+1e-300) for z in roots)>1e-7:
        import sympy as sp
        P=sp.Poly.from_list(list(reversed(g)),sp.Symbol('t')).sqf_part()
        if P.count_roots(-sp.oo,0)!=P.degree():return -1
        return float('inf')
    return min(abs(b/a) for a,b in zip(roots,roots[1:]))
best={}
for m in range(1,16):
    for s in range(2,16):
        for q,p in [(2**a,2**b) for a,b in ((0,1),(1,1),(2,2),(4,4),(1,5),(5,1),(12,4),(4,12),(12,12),(12,1))]:
            for r in sorted(set([m+s,max(5,m+s-2),max(5,m+1)])):
                if not 5<=r<=m+s:continue
                g=G(m,q,s,p,r,0);v=score(g)
                if v<best.get(r,(1e9,))[0]:best[r]=(v,m,q,s,p)
                if v<0:print("FOUND",m,q,s,p,r,g,flush=True);raise SystemExit
    print(m,min((a for a in best.values()),default=None),flush=True)
```

