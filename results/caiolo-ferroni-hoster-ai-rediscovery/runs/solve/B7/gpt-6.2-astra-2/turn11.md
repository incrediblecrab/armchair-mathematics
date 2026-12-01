```python
# In a rank-r sparse paving matroid the only change from U(r,n) below
# the top is that each circuit-hyperplane replaces r Boolean (r-1)-flats
# by one U(r-1,r). Thus the gamma polynomial is a pencil A-cD.
# Count all c simultaneously, using one exact sign test in each gap.
from functools import lru_cache
from math import comb
from fractions import Fraction as Q
import numpy as np

@lru_cache(None)
def fib(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def inc(a,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c):a[i+j]+=m*x*y
@lru_cache(None)
def unif(r,n,aug):
    if not r:return (1,)
    h=[0]*((r if aug else r-1)//2+1)
    for k in range(r):
        d=r-k
        inc(h,unif(k,k,True),fib(d if aug else d-1),(-1)**(d+1)*comb(n,k))
    return tuple(h)
def sign(h,t):
    p,q=t.as_integer_ratio();v=h[-1];scale=1
    for a in reversed(h[:-1]):
        scale*=q;v=v*p+a*scale
    return (v>0)-(v<0)
def roots(h):
    return sorted(np.roots(np.array(h[::-1],dtype=float)/float(h[-1])),key=lambda z:z.real)
verified=0;unresolved=[];found=False;near=(100,None)
for r in range(5,27):
    D=[r*a-b for a,b in zip(unif(r-1,r-1,True),unif(r-1,r,True))]
    for n in list(range(r+1,r+42))+[3*r,5*r,r*r,500,10**4,10**6]:
        A=unif(r,n,False)
        # Both circuit-hyperplanes and their complements form packings.
        C=min(comb(n,r-1)//r,comb(n,r+1)//(n-r))
        B=[x-C*y for x,y in zip(A,D)]
        z,w=roots(A),roots(B)
        if all(a.imag==0 for a in z+w):
            pts=[Q(float((max(a.real,b.real)+min(aa.real,bb.real))/2))
                 for a,aa,b,bb in zip(z,z[1:],w,w[1:])]
            if all(a<b for a,b in zip(pts,pts[1:])) and all(t<0 for t in pts) and min(A[0],B[0],A[-1],B[-1])>0 and all(
                    sign(A,t)==sign(B,t)==(-1)**(len(A)-2-i) for i,t in enumerate(pts)):
                verified+=1
                continue
        unresolved.append((r,n,C))
        for j in range(1,21):
            c=C*j//20
            h=[x-c*y for x,y in zip(A,D)]
            if any(abs(x.imag)>1e-6*abs(x) for x in roots(h)):
                import sympy as sp
                p=sp.Poly.from_list(h[::-1],sp.Symbol('t')).sqf_part()
                if p.count_roots()<p.degree():
                    print("BAD PENCIL; need packing realizing c:",r,n,c,h,flush=True)
                    found=True;break
        if found:break
    if found:break
print("exactly certified parameter pairs (all feasible counts):",verified,
      "unresolved",len(unresolved),unresolved[:12])
```

