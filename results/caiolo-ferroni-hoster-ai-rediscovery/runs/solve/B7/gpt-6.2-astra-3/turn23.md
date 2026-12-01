```python
from math import comb, prod, isqrt
from functools import lru_cache as memo
import random

# Free product M square N: rank(A+B)=min(r_M(A)+|B|,r(M)+r_N(B)).
# Use products of projective geometries for M; N is a parallelized geometry.
@memo(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def fh(lo,r):
    a=[0]*(r+1);b=[0]*r
    for j,c,p in lo:
        d=r-j;s=c*(-1)**(d+1)
        for k,t in enumerate(p):
            v=s*t;a[k]+=v
            if k+d+1<=r:a[k+d+1]-=v
            b[k]+=v
            if k+d<r:b[k+d]-=v
    for k in range(1,r+1):a[k]+=a[k-1]
    for k in range(1,r):b[k]+=b[k-1]
    return a,b
@memo(None)
def geom_bool(a,p,b):
    if a+b==0:return (1,)
    return fh([(i+j,Q(a,i,p)*comb(b,j),geom_bool(i,p,j))
               for i in range(a+1) for j in range(b+1) if i+j<a+b],a+b)[0]
@memo(None)
def span(b,q,t,s):
    if s<b:return 0
    v=comb(t*Q(b,1,q),s)
    return v-sum(Q(b,i,q)*span(i,q,t,s) for i in range(b))
@memo(None)
def free(a,p,b,q,t,r):
    if not r:return ([1],[1])
    lo=[]
    for i in range(min(a,r)):
        for s in range(r-i):
            n=sum(Q(b,j,q)*span(j,q,t,s) for j in range(max(0,s-a+i+1),min(b,s)+1))
            if n:lo.append((i+s,Q(a,i,p)*n,geom_bool(i,p,s)))
    for j in range(min(b+1,r-a)):
        lo.append((a+j,Q(b,j,q),free(a,p,j,q,t,a+j)[0]))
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
random.seed(703);cnt=0
for _ in range(1600):
    a,b=random.randint(2,10),random.randint(2,10)
    r=random.randint(min(a+b,5),a+b)
    p,q,t=(random.choice([1,2,7,127,65537]) for _ in range(3))
    h=free(a,p,b,q,t,r)[1]
    if not real(h):print("free product failure",a,p,b,q,t,r,h);break
    cnt+=1
else:print("exact projective free product tests",cnt)
```
