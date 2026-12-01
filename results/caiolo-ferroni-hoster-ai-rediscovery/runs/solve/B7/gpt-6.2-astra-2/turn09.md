```python
# The rank-2 base case was wrong: its dual Chow polynomial is
# (number of atoms - 1)*(1+x), not necessarily 1+x. Only ranks 0 and 1
# have universal gamma-polynomial 1. Recompute the series-extension family.
import math, random, time
import numpy as np
from functools import lru_cache
from collections import Counter
from itertools import product

@lru_cache(None)
def fib(d):
    return tuple((-1)**i*math.comb(d-i,i) for i in range(d//2+1))

@lru_cache(None)
def smallchoices(p):
    z=Counter()
    for v in product(*(range(n+1) for n in p)):
        u=tuple(sorted(x for x in v if x>=2))
        z[v.count(1),u]+=math.prod(math.comb(n,y) for n,y in zip(p,v))
    return z

@lru_cache(None)
def gamma(b,s,p):
    r=b+sum(i-1 for i in p)
    if r<=1:return (1,)
    k=s+len(p)-b
    h=[(-1)**(r+1)*v for v in fib(r-1)]
    def inc(w,d,n):
        n*=(-1)**(d+1)
        for j,y in enumerate(fib(d)):
            a=n*y
            for i,x in enumerate(w):h[i+j]+=a*x
    for (a,u),mult in smallchoices(p).items():
        e=sum(x-1 for x in u)
        if a==0 and 0<len(u)<=k and r>e:
            inc(gamma(0,0,u),r-e,mult)
        for l in range(max(0,k+1-len(u)-a),s+1):
            c=l+a+len(u)-k
            d=r-c-e
            if d:inc(gamma(c,a+l,u),d,mult*math.comb(s,l))
    return tuple(h)

def bad(h):
    if min(h)<=0:raise ValueError(("unexpected coefficient",h))
    if len(h)<3:return False
    if len(h)==3:return h[1]*h[1]<4*h[0]*h[2]
    s=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(h)]
    z=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-6*max(1e-50,abs(x)) for x in z):
        import sympy as sp
        p=sp.Poly.from_list(list(reversed(h)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False

# An independent integer-only certificate for a successful scan: at
# degree(h)+1 increasing negative rational arguments, opposite signs in
# consecutive gaps imply all roots are real and negative. Use numerical
# roots only to propose the test points, not for the sign decisions.
from fractions import Fraction
def certify(h):
    if len(h)<=2:return True
    if len(h)==3:return h[1]**2>=4*h[0]*h[2]
    roots=np.roots(np.array(h[::-1],dtype=float)/h[-1])
    if any(z.imag!=0 or z.real>=0 for z in roots):return False
    z=sorted(float(v.real) for v in roots)
    pts=[Fraction(math.floor(z[0])-2)]
    pts.extend(Fraction((a+b)/2) for a,b in zip(z,z[1:]))
    pts.append(Fraction(0))
    def sign(t):
        v=h[-1];scale=1
        for a in reversed(h[:-1]):
            scale*=t.denominator
            v=v*t.numerator+a*scale
        return (v>0)-(v<0)
    signs=list(map(sign,pts))
    return all(a*b==-1 for a,b in zip(signs,signs[1:]))

assert gamma(3,4,())==(3,5) and gamma(5,5,())==(1,22,16)
assert gamma(1,1,(3,))==gamma(3,4,())  # lengthening an edge of a 2-circuit
random.seed(719)
t0=time.monotonic();verified=set()
for it in range(1200):
    m=random.randrange(1,5)
    p=tuple(sorted(random.randrange(2,7 if m<3 else 5) for _ in range(m)))
    b=random.randrange(1,13)
    s=random.choice([max(0,b+1-m),b+1,b+5,25,100,10**3,10**6])
    h=gamma(b,s,p)
    if bad(h):
        print('FOUND: base rank, singleton count, series class sizes, gamma',b,s,p,h,flush=True)
        break
    if certify(h):verified.add((b,s,p))
    if (it+1)%100==0:print('tested',it+1,'distinct exactly certified',len(verified),flush=True)
    if time.monotonic()-t0>235:break
print("distinct exactly certified:",len(verified))
```
