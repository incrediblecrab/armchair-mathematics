```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def F(s,n,q):
    if s==0:return (1,)
    p=[0]*(s+1)
    for j in range(s):
        a=(-1)**(s-j+1)*Q(n,j,q)
        for t,v in enumerate(F(j,j,q)):
            for k in range(s-j+1):p[k+t]+=a*v
    return tuple(p)
def rr(g):
    a=g[::-1]
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[v*(len(a)-1-i) for i,v in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(2):
            c=h[0];h=[v*b[0]-(b[i]*c if i<len(b) else 0) for i,v in enumerate(h)][1:]
            t=gcd(*h) if h else 1
            if t>1:h=[v//t for v in h]
        if h[0]>=0:
            if not h[0]:
                import sympy as sp
                p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
                return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
            return False
        a,b=b,[-v for v in h]
    return True
def gamma(h):
    a=list(h); d=len(a)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[j+i]-=v*comb(d-2*i,j)
    assert not any(a)
    return g
random.seed(7320);start=time.monotonic();ncheck=0
while time.monotonic()-start<180 and ncheck<100000:
    r=random.randint(5,18);s=r-1;h=random.randint(r,r+10);n=random.randint(h+1,min(55,3*h));q=random.choice([2,3,7,31,256])
    # Certified packing from a lifted MRD code; also investigate the counting bound.
    cap=q**(max(n-h,h)*max(0,min(h,n-h)-(h-s)))
    maxcnt=Q(n,s,q)//Q(h,s,q)
    z=random.choice([1,cap,maxcnt,random.randint(1,min(cap,maxcnt)),random.randint(1,maxcnt)])
    y=Q(n,s,q)-z*Q(h,s,q)
    poly=[y*a+z*b-c for a,b,c in zip(F(s,s,q),F(s,h,q),F(s,n,q))]
    g=gamma(poly);ncheck+=1
    if not rr(g):print('q-paving candidate',r,h,n,q,z,cap,maxcnt,poly,g);break
else:print('checked',ncheck,'q-paving templates')
```
