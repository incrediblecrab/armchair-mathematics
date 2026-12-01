```python
from math import comb,log10
from functools import lru_cache
import sympy as S
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def row(k,last,it):
    g=[0]*((k-last)//2+1)
    for d,v,P in it:
        t=k-d
        for j in range((t-last)//2+1):
            w=(-1)**(t+j+1)*v*comb(t-last-j,j)
            for i,b in enumerate(P):g[i+j]+=w*b
    return tuple(g)
@lru_cache(None)
def F(k,n,p):
    return row(k,False,[(d,ga(n,d,p),F(d,d,p)) for d in range(k)]) if k else (1,)
def calc(k,n,p,l,h,b,q,r):
    G=[]
    for i in range(1,k+1):
        for j in range(l+1):
            last=(i,j)==(k,l);d=i+j
            if d>=r and not last:continue
            if last:d=r
            def up(a,e):
                return (1 if i==k else ga(n-a,i-a,p))*ga(l-e,j-e,q)*q**((l-j)*(i-a))
            it=[(e,up(0,e)*ga(h,e,b),F(e,e,b)) for e in range(min(j,h)+1) if e<d]
            it.extend((a+e,up(a,e),P) for a,e,P in G if a<=i and e<=j)
            G.append((i,j,row(d,last,it)))
    return G[-1][-1]
t=S.symbols('t')
for q in [2,4,16,256,65536]:
 for n,p in [(5,q),(3,q),(5,2),(3,1)]:
    g=calc(3,n,p,8,7,2,q,11)
    poly=S.Poly.from_list(g[::-1],t).primitive()[1]
    print(q,n,p,'roots',poly.count_roots(-S.oo,0),'slopes',[round(log10(i)-log10(j),3) for i,j in zip(g,g[1:])],flush=True)
```

