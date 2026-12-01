```python
from math import comb,log10
from functools import lru_cache
import sympy as S
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def calc(s,k,l,h,r,p,q):
    G={}
    for i in [*range(k),s]:
        for j in [*range(h),l]:
            last=(i,j)==(s,l); n=min(k,i)+min(h,j)
            if n>=r and not last:continue
            if last:n=r
            if n==0:G[i,j]=(0,[1]);continue
            g=[0]*((n-last)//2+1)
            for (a,b),(m,P) in G.items():
                if a>i or b>j:continue
                d=n-m
                w=ga(i,a,p)*ga(j,b,q)*q**((j-b)*min(a,k))*(1 if d%2 else -1)
                for e,z in enumerate(u(d-last)):
                    v=w*z
                    for f,y in enumerate(P):g[e+f]+=v*y
            G[i,j]=(n,g)
    return G[s,l][1]
t=S.symbols('t')
for s,k,l,q in [(17,12,7,65536),(17,12,3,65536),(14,12,7,65536),(12,12,7,16),(12,12,7,65536),(17,12,7,16),(17,12,7,4),(12,12,7,2)]:
    g=calc(s,k,l,1,k+1,q,q); p=S.Poly.from_list(g[::-1],t).primitive()[1]
    # Avoid huge integer pseudo-remainder intermediates via interval sign tests if possible
    cnt=p.count_roots(-S.oo,0)
    print(s,k,l,q,'count',cnt,'degree',p.degree(),'normalized logs',[round(log10(g[i])-log10(g[0]),3) for i in range(len(g))],flush=True)
```

