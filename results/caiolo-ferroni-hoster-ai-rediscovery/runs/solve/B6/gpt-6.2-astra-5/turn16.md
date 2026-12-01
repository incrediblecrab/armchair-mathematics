```python
from math import comb, log
from functools import lru_cache
import sympy as S
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def glue(a,b,p,q,r,delete,sa,sb):
    G={}
    for E in [0,1]:
        for i in range(E,a+E):
            for j in range(E,b+E):
                last=(i,j,E)==(a,b,1)
                k=i+j-E
                if k>=r and not last or delete and E and k==1:continue
                if last:k=r
                if not k:G[E,i,j]=(0,[1]);continue
                g=[0]*((k-last)//2+1)
                for (e,h,l),(d,P) in G.items():
                    if h>i or l>j or e>E or E>e and (h==i or l==j):continue
                    I=sa if i==a else i;J=sb if j==b else j
                    v=(1 if h==i else ga(I-E,h-e,p))*(1 if l==j else ga(J-E,l-e,q))
                    if E and not e:v*=p**h*q**l
                    t=k-d;v*=1 if t%2 else -1
                    for y in range((t-last)//2+1):
                        w=v*(-1)**y*comb(t-last-y,y)
                        for z,c1 in enumerate(P):g[y+z]+=w*c1
                G[E,i,j]=k,g
    return G[1,a,b][1]
t=S.symbols('t')
for a,b,p,q,r,de,sa,sb in [(5,9,256,65536,9,1,11,15),(5,9,4,16,9,1,11,15),(5,9,2,4,9,1,11,15),(3,5,4,16,5,1,6,9),(3,5,16,256,5,1,6,9)]:
    g=glue(a,b,p,q,r,de,sa,sb)
    P=S.Poly.from_list(g[::-1],t).primitive()[1]; d=P.degree()
    print((a,b,p,q,r,de,sa,sb),'neg roots',P.count_roots(-S.oo,0),'degree',d,'ln slopes',[round(log(x)-log(y),3) for x,y in zip(g,g[1:])],flush=True)
```
