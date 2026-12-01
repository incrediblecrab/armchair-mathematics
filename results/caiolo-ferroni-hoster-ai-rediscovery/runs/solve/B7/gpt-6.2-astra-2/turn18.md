```python
# Cographic K_{3,m} and perturbations: three hubs with a,b,c direct edge
# multiplicities and t extra vertices each joined once to all three hubs.
# Flats correspond to complements of bridgeless subgraphs. In such a
# subgraph, an extra vertex either vanishes, remains a tripod, or becomes
# a two-edge path (equivalent to one edge after cographic simplification).
import math,time
import numpy as np
from itertools import product
from functools import lru_cache as memo
from fractions import Fraction
C=math.comb
@memo(None)
def fib(d):
    return [(-1)**i*C(d-i,i) for i in range(d//2+1)]
@memo(None)
def tripod(t):
    return [(u,a,b,c,C(t,u)*C(t-u,a)*C(t-u-a,b)*C(t-u-a-b,c))
            for u in range(t+1) for a in range(t-u+1)
            for b in range(t-u-a+1) for c in range(t-u-a-b+1)]
def rank(a,b,c,t):
    ne=(a>0)+(b>0)+(c>0)
    return a+b+c+2*t-(2 if t else min(2,ne))
def cyclic(a,b,c,t):
    non=(a>0)+(b>0)+(c>0)
    return t>=2 or (t==1 and non>=2) or (not t and (non==3 or min([x for x in (a,b,c) if x]+[2])>=2))
@memo(None)
def cf(a,b,c,t):
    r=rank(a,b,c,t)
    if r<=1:return (1,)
    # Each state determines a count indexed by rank and H of the upper
    # interval. Merge isomorphic complements under permutations of hubs.
    from collections import Counter
    cc=Counter()
    for u,x,y,z,n in tripod(t):
        for i,j,k in product(range(a+1),range(b+1),range(c+1)):
            A,B,D=sorted((x+i,y+j,z+k))
            if cyclic(A,B,D,u):
                cc[A,B,D,u]+=n*C(a,i)*C(b,j)*C(c,k)
    h=[0]*((r-1)//2+1)
    for (i,j,k,u),n in cc.items():
        s=rank(i,j,k,u);d=r-s
        if d==0:continue
        g=cf(i,j,k,u)
        for v,y in enumerate(fib(d if s else d-1)):
            z=y*n*(-1)**(d+1)
            for w,x in enumerate(g):h[v+w]+=z*x
    return tuple(h)
def check(h):
    if len(h)<3:return True
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    z=sorted(np.roots(np.array(h[::-1],dtype=float)/h[-1]),key=lambda u:u.real)
    ts=[Fraction(float((a.real+b.real)/2)) for a,b in zip(z,z[1:])]
    def sign(t):
        a,b=t.as_integer_ratio();v=h[-1];scale=1
        for c in reversed(h[:-1]):
            scale*=b;v=v*a+c*scale
        return (v>0)-(v<0)
    if all(t<0 for t in ts) and all(a<b for a,b in zip(ts,ts[1:])) and all(sign(t)==(-1)**(len(h)-2-i) for i,t in enumerate(ts)):return True
    import sympy as sp
    p=sp.Poly.from_list(list(reversed(h)),sp.Symbol('t'))
    return sum(m for _,m in p.intervals())==p.degree()
assert cf(0,0,4,0)==(3,5)  # dual of four parallel edges is U(3,4)
start=time.monotonic();done=0
cases=sorted({(a,b,c,t) for t in range(10) for a in range(4) for b in range(a,6)
              for c in range(b,10) if cyclic(a,b,c,t) and 5<=rank(a,b,c,t)<=19},
              key=lambda s:(rank(*s),s))
for state in cases:
    h=cf(*state)
    if not check(h):
        print("FOUND: cographic edge multiplicities a,b,c and tripod count, gamma",state,h,flush=True)
        break
    done+=1
    if time.monotonic()-start>235:break
print("exactly certified",done,"of",len(cases),"last state",state)
```
