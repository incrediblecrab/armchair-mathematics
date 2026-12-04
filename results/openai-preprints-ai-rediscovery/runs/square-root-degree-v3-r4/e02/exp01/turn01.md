```python
from math import comb
from collections import Counter
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def H(n,r,j): # sum over the r-shell of a fixed j-character
    return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(j+1))
def parts(n,k,m):
    if n==0:
        if k==0: yield ()
        return
    for i in range(m,k//n+1):
        for p in parts(n-1,k-i,i): yield (i,)+p
def shells(n,K,b,c):
    out=[]
    for r in range(n+1):
        z=16*C(n,r)-K*H(n,r,1)-b*H(n,r,3)-c*H(n,r,5)
        if z%32 or not 0<=z<=32*C(n,r): return
        out.append(z//32)
    return tuple(out)
G={}
for n in range(13,37):
    for K in range(36,35*n//(n-1)+1):
        d=K-35
        profiles=list(parts(n,K,d))
        for u in (-1,1):
            for r in range(n+1):
                b=40*u-2*K-8*u*r
                c=16*u-K-b
                S=shells(n,K,b,c)
                if S is None or 6*b > -d*n*(n-1): continue
                ps=[]
                for p in profiles:
                    if any(x==d for x in p) and d*(n-1)%2: continue
                    if 3*b < sum(d-2*min(x,y) for i,x in enumerate(p) for y in p[i+1:]): continue
                    if sum(x*x for x in p)+abs(b)+abs(c)>256: continue
                    ps.append(p)
                if ps: G[n,K,u,r]=(b,c,S,ps)
for n in range(13,37):
    rec=[(K,u,r,b,c,len(ps)) for (m,K,u,r),(b,c,S,ps) in G.items() if m==n]
    if rec: print(n,rec)
```
