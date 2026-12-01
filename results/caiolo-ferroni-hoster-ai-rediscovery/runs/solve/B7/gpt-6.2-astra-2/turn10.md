```python
# Higher ranks and truncations of Dowling geometries. Upper intervals of
# Q_n(G) of corank j are Q_j(G); group order q is arbitrary. Truncation
# commutes with contraction at any flat retained below the new top.
import math, time
from functools import lru_cache
import numpy as np
from fractions import Fraction
from itertools import chain

@lru_cache(None)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def inc(h,p,f,n):
    for j,y in enumerate(f):
        v=n*y
        for i,x in enumerate(p):h[i+j]+=x*v
def whit(N,q,kind):
    W=[[1]]
    for n in range(1,N+1):
        a=W[-1]+[0];b=[0]+W[-1]
        if kind=='dow':W.append([y+(1+i*q)*x for i,(x,y) in enumerate(zip(a,b))])
        if kind=='pg':W.append([q**i*x+y for i,(x,y) in enumerate(zip(a,b))])
    return W
def sign(h,t):
    p,q=t.as_integer_ratio(); y=h[-1];scale=1
    for v in reversed(h[:-1]):
        scale*=q;y=y*p+v*scale
    return (y>0)-(y<0)
def cert(h):
    if len(h)<3:return True
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    # Scale the variable by a rational with numerator h[0] and denominator
    # h[1], multiplied by degree. Use normalized floats only to find gaps.
    k=len(h)-1;s=Fraction(h[0]*k,h[1]); ln=math.log(s.numerator)-math.log(s.denominator)
    lg=[math.log(c)+i*ln for i,c in enumerate(h)]
    z=sorted(np.roots([math.exp(y-max(lg)) for y in reversed(lg)]),key=lambda u:u.real)
    ts=[s*Fraction(float((a.real+b.real)/2)) for a,b in zip(z,z[1:])]
    return all(sign(h,t)==(-1)**(k-i-1) for i,t in enumerate(ts))
def run(N,q,kind,cuts):
    W=whit(N,q,kind); yes=0
    for ell in cuts:
        H={1:[1]}
        for r in range(2,N-ell+1):
            n=r+ell
            h=[(-1)**(r+1)*v for v in fib(r-1)]
            for j in range(1,r):
                d=r-j
                inc(h,H[j],fib(d),(-1)**(d+1)*W[n][n-d])
            H[r]=h
            if r>=5:
                if cert(h):yes+=1
                else:
                    # Use exact Descartes isolation, stopping at first
                    # unresolved high-degree instance to avoid costly guesses.
                    from sympy import Poly, symbols
                    p=Poly.from_list(h[::-1],symbols('t'))
                    intervals=p.intervals()
                    count=sum(m for interval,m in intervals)
                    if count<p.degree():
                        print('FOUND:',kind,q,n,r,h,'real root count',count,flush=True)
                        return False
                    yes+=1
    print(kind,q,yes,"certified",flush=True);return True
for kind,q in chain((('dow',q) for q in (1,2,6,1009,10**6)),(('pg',q) for q in (2,7,101))):
    if not run(43,q,kind,(0,1,3,7,15)):break
```
