```python
from math import comb, gcd, log2, floor, ceil
from functools import lru_cache, reduce
from fractions import Fraction
import sympy as sp

@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@lru_cache(None)
def inside(x,c,a,f,p,q):
    return Q(c,f,p)*sum((-1)**i*p**comb(i,2)*Q(c-f,i,p)*Q(x-f-i,a-f-i,q) for i in range(min(c-f,a-f)+1))

def calc(s,b,p,q,cap,extra):
    spine=[(x,c) for x in range(s+1) for c in range(x+1) if inside(s,s,x,c,p,q)>0]
    T=sorted([(x,c,e,t) for x,c in spine for e in range(extra+1) for t in range(b+1) if x+e+t<cap],key=lambda v:v[0]+v[2]+v[3])+[(s,s,extra,b)]
    F=[]
    for i,(x,c,e,t) in enumerate(T):
        if not i:F.append([1]);continue
        last=i==len(T)-1;r=cap if last else x+e+t
        g=[0]*((r-last)//2+1)
        for j,(a,f,h,k) in enumerate(T[:i]):
            if a>x or f>c or h>e or k>t:continue
            co=inside(x,c,a,f,p,q)*Q(e,h,q)*q**((x-a)*h)*Q(t,k,p)*p**((c-f)*k)
            if not co:continue
            d=r-(a+h+k);v=co if d%2 else -co
            for z in range((d-last)//2+1):
                m=v*(-1)**z*comb(d-last-z,z)
                for l,w in enumerate(F[j]):g[l+z]+=w*m
        F.append(g)
    return F[-1]

def brackets(g):
    m=len(g)-1;vals=[];d=1000
    logs=[log2(a)-log2(b) for a,b in zip(g,g[1:])]
    lo=floor(min(logs))-4; hi=ceil(max(logs))+4
    for k in range(lo*32,hi*32+1):
        a,b=(Fraction(round(d*2**((k%32)/32)),d)*Fraction(2)**(k//32)).as_integer_ratio()
        v=sum(z*(-a)**i*b**(m-i) for i,z in enumerate(g))
        if v and (not vals or vals[-1][1]*v<0):
            vals.append(((-a,b),1 if v>0 else -1))
    return [x for x,v in vals]

for p,m in [(2,2),(7,4),(503,12)]:
    g=calc(9,7,p,p**m,17,2);pts=brackets(g)
    print("case",p,m,"certified negative roots",len(pts)-1,"degree",len(g)-1,"points",pts,flush=True)
    if p==2:
        t=sp.Symbol("t");P=sp.Poly.from_list(g[::-1],t)
        print("SymPy exact count",P.count_roots(-sp.oo,0),flush=True)
```
