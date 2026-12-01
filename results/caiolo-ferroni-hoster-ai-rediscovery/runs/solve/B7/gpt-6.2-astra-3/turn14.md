```python
from math import comb, prod, isqrt
from functools import lru_cache as memo
from itertools import product
import random

# Node = a uniform truncation of a direct sum of earlier nodes.
# Atomic nodes are finite projective geometries or Boolean matroids.
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def rk(T):return T[0]
def PG(n,q):return (n,q) if n>1 else (n,1)
def node(p,r):
    p=tuple(sorted(t for t in p if rk(t)))
    if not p:return (0,1)
    if r==1:return (1,1)
    if len(p)==1 and rk(p[0])==r:return p[0]
    return (r,0,p)
@memo(None)
def lower(T):
    r,q=T[:2]
    if q:return [(PG(i,q),Q(r,i,q)) for i in range(r+1)]
    out={T:1}
    for l in product(*(lower(N) for N in T[2])):
        j=sum(rk(u) for u,c in l)
        if j>=r:continue
        v=node([u for u,c in l],j)
        out[v]=out.get(v,0)+prod(c for u,c in l)
    return list(out.items())
@memo(None)
def FH(T):
    r=rk(T)
    if r==0:return ((1,),(1,))
    f=[0]*(r+1);h=[0]*r
    for v,c in lower(T):
        j=rk(v)
        if j==r:continue
        d=r-j;m=c*(-1)**(d+1)
        for k,b in enumerate(FH(v)[0]):
            z=m*b;f[k]+=z;h[k]+=z
            if k+d+1<=r:f[k+d+1]-=z
            if k+d<r:h[k+d]-=z
    for k in range(1,r+1):f[k]+=f[k-1]
    for k in range(1,r):h[k]+=h[k-1]
    return tuple(f),tuple(h)
def gamma(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 return g
def real(g):
 d=len(g)-1;pn=0;pd=1
 for i in range(1,d):
    L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
    a=isqrt(g[i-1]*L*L//g[i+1])
    if a*pd<=pn*L or sum(t*(-a)**j*L**(d-j) for j,t in enumerate(g))*(-1)**i<=0:break
    pn,pd=a,L
 else:return True
 import sympy as sp
 P=sp.Poly.from_list(g[::-1],sp.Symbol('x'));return sum(m*p.count_roots(-sp.oo,0) for p,m in P.sqf_list()[1])==d
random.seed(1473)
cnt=0
for it in range(1000):
    l=[PG(random.randint(2,8),random.choice([1,1,2,7,127,65537])) for _ in range(random.randint(2,5))]
    while len(l)>1:
        a=l.pop(random.randrange(len(l)));b=l.pop(random.randrange(len(l)))
        r=random.randint(min(5,rk(a)+rk(b)),min(12,rk(a)+rk(b)))
        l.append(node((a,b),r))
    if rk(l[0])>=5:
        g=gamma(FH(l[0])[1]);cnt+=1
        if not real(g):print("failure",l,g);break
    if it%10==0:FH.cache_clear();lower.cache_clear()
else:print("exact iterated truncation/direct sum cases",cnt)
```
