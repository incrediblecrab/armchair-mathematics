```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb, gcd
import sympy as S

def solver(q):
    @cache
    def gaussian(n,j):
        if j == 0 or j == n:
            return 1
        return gaussian(n-1,j-1) + q**j * gaussian(n-1,j)

    @cache
    def h(k,a,b,bottom=False):
        if a>b:
            return h(k,b,a,bottom)
        r=k+a+b
        if not r:
            return (1,)
        diff=[0]*(r+2)
        for u,v,w in product(range(k+1),range(a+1),range(b+1)):
            d=u+v+w
            if not d or (bottom and v+w==0):
                continue
            c=((-1)**(d+1)*gaussian(k,u)*gaussian(a,v)*gaussian(b,w)
               *q**((k-u)*(v+w)))
            for i,z in enumerate(h(k-u,a-v,b-w)):
                term=c*z
                diff[i]+=term
                diff[i+d+1]-=term
        p=list(accumulate(diff))
        assert p[r:]==[-(-1)**r,0]
        p=tuple(p[:r])
        assert p==p[::-1]
        return p
    return h

def gamma(h):
    p=list(h)
    n=len(p)-1
    g=[]
    for i in range(n//2+1):
        z=p[i]
        g.append(z)
        for j in range(n-2*i+1):
            p[i+j]-=z*comb(n-2*i,j)
    assert not any(p)
    while len(g)>1 and not g[-1]:
        g.pop()
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    c=gcd(*p)
    return [v//c for v in p] if c>1 else p

def chain(p):
    p=primitive(list(p))
    seq=[p]
    b=primitive([i*p[i] for i in range(1,len(p))])
    while b:
        seq.append(b)
        r=p
        while len(r)>=len(b):
            shift=len(r)-len(b)
            c=r[-1] if b[-1]>0 else -r[-1]
            r=[abs(b[-1])*z for z in r]
            for i,z in enumerate(b):
                r[shift+i]-=c*z
            r=primitive(r)
        p,b=b,[-v for v in r]
    return seq

def variations(values):
    signs=[v>0 for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def certificate(p):
    seq=chain(p)
    if len(seq[-1])>1:
        f=S.Poly.from_list(p[::-1],S.Symbol("x"),domain=S.ZZ).sqf_part()
        seq=chain([int(z) for z in reversed(f.all_coeffs())])
    return (len(seq[0])-1,
            variations(f[-1]*(-1)**(len(f)-1) for f in seq),
            variations(f[0] for f in seq),
            variations(f[-1] for f in seq))

for q in (2,3,4,8,64):
    h=solver(q)
    if q==2:
        assert gamma(h(2,4,4,True))==[
            533729280,34633625616,321048904356,622985230929,202910527710]
    passed=simple=kurtz=0
    best=None
    signatures=Counter()
    for k in range(2,6):
        for a in range(1,9):
            for b in range(a,9):
                H=h(k,a,b,True)
                g=gamma(H)
                m=len(g)-1
                sf,vm,v0,vp=certificate(g)
                signatures[sf,vm,v0,vp]+=1
                if g[0]<=0 or vm-v0!=sf:
                    sig=certificate(H)
                    print("Investigate (q,k,a,b)",(q,k,a,b),"H ascending",H,
                          "G ascending",g,"square-free H (degree,V-,V0,V+)",sig,
                          "distinct nonreal H zeros",sig[0]-(sig[1]-sig[3]),flush=True)
                else:
                    passed+=1
                    simple+=int(sf==m and len(H)-1-2*m<=1)
                strong=all(z>0 for z in g)
                for i in range(1,m):
                    u,v=g[i]**2,g[i-1]*g[i+1]
                    strong &= u>4*v
                    if v>0 and (best is None or u*best[1]<best[0]*v):
                        best=(u,v,(k,a,b,i))
                kurtz+=int(strong)
    u,v,where=best
    print("q",q,"negative-rooted H",passed,"/144; simple H",simple,
          "strict Kurtz",kurtz,"floor(10^6 * minimum gamma ratio)",10**6*u//v,
          "at (k,a,b,i)",where,"gamma Sturm histogram",sorted(signatures.items()),
          flush=True)
```
