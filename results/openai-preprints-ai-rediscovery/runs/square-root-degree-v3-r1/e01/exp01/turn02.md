```python
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction as F
import sympy as S
from collections import Counter

def coeff(k):
    e,h,s,r=k
    A=(1-2*e)*s
    H=(2*h-1)*r
    return (e,A,3*(h-e)-2*A-H,A+H-2*(h-e))

def layer_ok(c,n):
    if any(c[n+1:]): return False
    return all(0<=sum(c[j]*comb(n-j,k-j) for j in range(min(3,k)+1))
               <=comb(n,k) for k in range(n+1))

allowed=[s for s in range(13) if any(layer_ok(coeff((0,h,s,r)),s)
                                      for h in range(2) for r in range(s+1))]
keys=[k for k in product(range(2),range(2),allowed,allowed) if layer_ok(coeff(k),12)]

# Independent coordinate reflections at the two points of the cycle,
# and interchange of the two stages, preserve the fixed-point multiplier.
def transform(k,inp,out):
    e,h,s,r=k
    if inp: e,h,s,r=h,e,r,s
    return (e^out,h^out,s,r)
def orbit(k,t):
    pairs=[(transform(k,i,j),transform(t,j,i)) for i,j in product(range(2),repeat=2)]
    return {p for pair in pairs for p in (pair,pair[::-1])}
reps=sorted({min(orbit(k,t)) for k,t in combinations_with_replacement(keys,2)})

x=S.symbols('x')
X=S.Poly(x,x,domain=S.ZZ)
ps={k:S.Poly.from_list(list(reversed(coeff(k))),gens=x,domain=S.ZZ) for k in keys}
def hornerI(c,l,u):
    a=b=F(0)
    for k in reversed(c):
        v=(a*l,a*u,b*l,b*u)
        a,b=min(v)+k,max(v)+k
    return a,b

def hits(k,t):
    g=ps[t].compose(ps[k])
    h=g-X
    if h.degree()<=0: return []
    d=g.diff()
    p=h.sqf_part()
    for bad in (d-3,d+3,X,X-1):
        p=p.exquo(p.gcd(bad))
    if p.degree()<=0: return []
    dc=[int(z) for z in reversed(d.all_coeffs())]
    out=[]
    for (a,b),m in p.intervals(inf=0,sup=1,eps=S.Rational(1,10**10)):
        while True:
            l,u=F(a),F(b)
            v,w=hornerI(dc,l,u)
            if v>3 or w< -3:
                out.append((l,u,v,w))
                break
            if -3<v and w<3: break
            a,b=p.refine_root(a,b,steps=6)
    return out

found={}
for k,t in reps:
    res=hits(k,t)
    if res: found[k,t]=res

print("orbits tested",len(reps),"hit orbits",len(found),"ordered hit pairs",
      sum(len(orbit(k,t)) for k,t in found))
for (k,t),roots in list(found.items())[:130]:
    print(k,t,[(str(l),str(u),round(float((v+w)/2),6)) for l,u,v,w in roots])
print("gate profiles involved, up to input/output reflections:")
profiles=Counter(min(transform(k,i,j) for i,j in product(range(2),repeat=2))
                 for pair in found for k in pair)
print(profiles)
```
