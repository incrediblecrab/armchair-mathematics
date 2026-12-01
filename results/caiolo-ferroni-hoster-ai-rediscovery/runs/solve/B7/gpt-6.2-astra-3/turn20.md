```python
from math import comb,prod,isqrt,factorial
from functools import lru_cache as memo
from collections import Counter
import sympy as sp

@memo(None)
def Q(n,k,q):
    if k==0 or n==k:return 1
    if q==1:return comb(n,k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
@memo(None)
def choices(n,q,d,m,r,j=1):
    if j>min(d,r) or not m:return [((),1)]
    out=[]
    for a in range(min(m,r//j)+1):
        v=((n if j==d else j,q,j),)*a
        c=comb(m,a)*(Q(n,j,q) if j<d else 1)**a
        for u,w in choices(n,q,d,m-a,r-j*a,j+1):out.append((v+u,c*w))
    return out
def calc(parts,r):
    lo=[((),1)]
    for (n,q,d),m in parts:
        nl=[]
        for L,c in lo:
            j=r-1-sum(t[2] for t in L)
            nl.extend((L+u,c*w) for u,w in choices(n,q,d,m,j))
        lo=nl
    f=[0]*(r+1);h=[0]*r
    for v,c in lo:
        d=r-sum(t[2] for t in v)
        for i,b in enumerate(F(tuple(sorted(v)))):
            z=b*c*(-1)**(d+1);f[i]+=z;h[i]+=z
            if i+d+1<=r:f[i+d+1]-=z
            if i+d<r:h[i+d]-=z
    for i in range(1,r+1):f[i]+=f[i-1]
    for i in range(1,r):h[i]+=h[i-1]
    return tuple(f),tuple(h)
@memo(None)
def F(v):
    return calc(Counter(v).items(),sum(t[2] for t in v))[0] if v else (1,)
def exact(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
cnt=0
for r in range(5,15):
 for d in (2,3,5,r-1):
  for q in (2,17,257):
   for m in set([r,q,q**(d//2),q**(d-1),q**d]):
    for t in (0,1,r):
     desc=[((d,q,d),m)]+([((2,2,2),t)] if t else [])
     if m*d+2*t<r:continue
     h=calc(desc,r)[1]
     if not exact(h):print("failure",r,desc,h);raise SystemExit
     cnt+=1
  choices.cache_clear()
print("exact high-multiplicity truncation tests",cnt)
```
