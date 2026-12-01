```python
from functools import lru_cache as memo
from math import comb,log,exp
import numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
def calc(r,aug,terms):
    if r==0:return (1,)
    g=[0]*((r-1+aug)//2+1)
    for j,f,b in terms:
        n=f*(-1)**(r-j+1)
        for u,x in enumerate(b):
            for v,y in enumerate(C(r-j-1+aug)):g[u+v]+=n*x*y
    return tuple(g)
@memo(None)
def direct(m,k,q,p):
    return calc(m+k,1,((i+t,ga(m,i,q)*ga(k,t,p),direct(i,t,q,p)) for i in range(m+1) for t in range(k+1) if i+t<m+k))
# Full PG(m-1,q) with a generic PG(k-1,p) placed inside a fixed k-flat.
@memo(None)
def enrich(m,k,q,p,r,aug):
    T=[]
    for d in range(min(m,r-1)+1):
        for c in range(max(0,d-m+k),min(k,d)+1):
            N=ga(k,c,q)*ga(m-k,d-c,q)*q**((k-c)*(d-c))
            if c==k:
                T.append((d,N,enrich(d,k,q,p,d,1)))
            else:
                for t in range(min(r-d,k-c)):
                    T.append((d+t,N*ga(k,t,p),direct(d,t,q,p)))
    return calc(r,aug,T)
def score(g):
    a=np.array([log(n) for n in g]);a-=np.linspace(a[0],a[-1],len(a))
    a=np.exp(a-max(a))
    v=np.roots(a[::-1]);w=np.roots(a)
    roots=sorted([z for z in v if abs(z)<=1]+[1/z for z in w if abs(z)<1],key=abs)
    if len(roots)!=len(g)-1 or max(abs(z.imag)/(abs(z.real)+1e-300) for z in roots)>1e-7:
        import sympy as sp
        from functools import reduce
        from math import gcd
        d=reduce(gcd,g)
        P=sp.Poly.from_list([n//d for n in reversed(g)],sp.Symbol('t')).sqf_part()
        if P.count_roots(-sp.oo,0)!=P.degree():return -1
        return float('inf')
    return min(abs(b/a) for a,b in zip(roots,roots[1:]))
best={}
for m in range(5,19):
    for k in range(2,m+1):
        for q,p in [(2**a,2**b) for a,b in ((1,1),(3,1),(1,3),(4,6),(4,8),(3,9),(3,12),(4,4),(8,9),(8,12),(8,16),(8,24),(12,8),(12,1))]:
            for r in sorted(set([m,max(5,m-2),max(5,(k+m)//2)])):
                g=enrich(m,k,q,p,r,0);s=score(g)
                if s<best.get(r,(1e9,))[0]:best[r]=(s,m,k,q,p)
                if s<0:print('FOUND',m,k,q,p,r,g,flush=True);raise SystemExit
    print(m,best[m],flush=True)
```

