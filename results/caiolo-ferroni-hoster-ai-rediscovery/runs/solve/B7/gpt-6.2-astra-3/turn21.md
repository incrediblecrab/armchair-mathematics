```python
from math import comb, prod, isqrt
from functools import lru_cache as memo
from itertools import product
import random

# Delete the common point of a parallel connection of projective geometries.
# An avoiding flat restricts to a direct sum. A flat spanning the deleted
# point is again a punctured parallel connection on the selected subspaces.
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def fh(lo,r):
    f=[0]*(r+1);h=[0]*r
    for j,c,p in lo:
        d=r-j;m=c*(-1)**(d+1)
        for k,t in enumerate(p):
            z=t*m;f[k]+=z;h[k]+=z
            if k+d+1<=r:f[k+d+1]-=z
            if k+d<r:h[k+d]-=z
    for k in range(1,r+1):f[k]+=f[k-1]
    for k in range(1,r):h[k]+=h[k-1]
    return tuple(f),tuple(h)
def part(v,P):
    return tuple(sorted((i,1 if i==1 else q) for i,(n,q) in zip(v,P) if i))
@memo(None)
def ordinary(P):
    r=sum(n for n,q in P)
    if not r:return (1,)
    return fh([(sum(v),prod(Q(n,i,q) if q>1 else 1 for i,(n,q) in zip(v,P)),ordinary(part(v,P)))
                for v in product(*(range(n+1) for n,q in P)) if sum(v)<r],r)[0]
@memo(None)
def star(P,r):
    if not r:return ((1,),(1,))
    lo=[]
    for v in product(*(range(n) for n,q in P)):
        j=sum(v)
        if j>=r:continue
        c=prod(Q(n-1,i,q) for i,(n,q) in zip(v,P))
        u=part(v,P)
        lo.append((j,c*prod(q**i for i,(n,q) in zip(v,P)),ordinary(u)))
        if 0<j<r-1:
            w=tuple(sorted((i+1,q) for i,(n,q) in zip(v,P) if i))
            lo.append((j+1,c,star(w,j+1)[0]))
    return fh(lo,r)
def real(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
random.seed(7303);cnt=0
for i in range(650):
    P=tuple(sorted((random.choice((2,2,2,3,4,5)),random.choice((2,3,17,257,2**20))) for k in range(random.randint(2,5))))
    n=1+sum(d-1 for d,q in P)
    if not 5<=n<=15:continue
    r=random.randint(max(5,n-3),n)
    h=star(P,r)[1]
    if not real(h):print("2-sum failure",P,r,h);break
    cnt+=1
    if i%20==0:star.cache_clear();ordinary.cache_clear()
else:print("exact punctured parallel connection tests",cnt)
```
