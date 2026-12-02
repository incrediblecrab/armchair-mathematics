```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

B = 160
mask = (1 << B)-1
@lru_cache(None)
def factors(a,L):
    return [factorial(a)*comb(j-1,a-1) for j in range(a,L+a+1)]

def child(D,T,a):
    U,V = [0]*a,[0]*a
    u=v=0
    for j,w in enumerate(factors(a,len(T)-1)):
        u += w*T[j]
        v += w*(T[j]+((D[-1]-D[j]) << B))
        U.append(u); V.append(v)
    return U,V

def walk(R,visit):
    def rec(d,e,D,T):
        if len(d)==R:
            visit(d,T)
        else:
            for a in range(1,6-e):
                U,V=child(D,T,a)
                rec(d+(a,),e+a-1,U,V)
    for a in range(1,6):
        T=[0]*a+[factorial(a)]
        rec((a,),a-1,T,T)

def unpack(w,h):
    return [(w>>(i*B))&mask for i in range(h+1)]

def finite(d,m):
    h=len(d)//2
    T=[0]*d[0]+[factorial(d[0])]
    D=T
    for a in d[1:]:
        D,T=child(D,T,a)
    c=[0]*(h+1)
    for j,w in enumerate(T):
        b=comb(m+j-1,j)
        for i,v in enumerate(unpack(w,h)): c[i]+=b*v
    return c

def inside(a,b):
    q=1
    while int(a*q)+1>=b*q: q*=2
    return Fraction(int(a*q)+1,q)

X=sp.Symbol("t")
def counts(c,t):
    p=sp.Poly.from_list([a*(-1)**i for i,a in reversed(list(enumerate(c)))],X)
    h=p.degree()
    # Exact Descartes isolation. Fall back to Sturm if any interval is ambiguous.
    rr=sorted(-y.real for y in np.roots(list(reversed(c))))
    endpoints=[Fraction(0)]+[inside(a,b) for a,b in zip(rr,rr[1:])]
    def sign(v):
        a,b=v.numerator,v.denominator
        s=sum(c[j]*(-a)**j*b**(h-j) for j in range(h+1))
        return (s>0)-(s<0)
    if all(sign(y)==(-1)**j for j,y in enumerate(endpoints)) and sign(t)!=0:
        q=sorted(set(endpoints+[t]))
        V=sum(sign(a)!=sign(b) for a,b in zip(q,q[1:]) if b<=t)
        return V,h
    return int(p.count_roots(0,sp.Rational(t.numerator,t.denominator))),int(p.count_roots(0,sp.oo))

for r in range(7,25):
    h=(r-1)//2
    lo=[(-1.,None,0)]*(h-1); hi=[(float('inf'),None,0)]*(h-1)
    nonreal=[]
    def visit(d,T):
        w2=sum((j+1)*v for j,v in enumerate(T))
        for m,w in ((2,w2),(0,T[-1])):  # 0 denotes the m -> infinity limit
            c=unpack(w,h)
            rr=np.roots([float(v) for v in reversed(c)])
            if any(abs(y.imag)>1e-9 or y.real>=0 for y in rr):
                if not nonreal: nonreal.append((d,m,c))
                continue
            t=sorted(-y.real for y in rr)
            for i in range(h-1):
                if t[i]>lo[i][0]: lo[i]=(t[i],d,m)
                if t[i+1]<hi[i][0]: hi[i]=(t[i+1],d,m)
    walk(r-1,visit)
    if nonreal:
        print(r,'inspect nonreal',nonreal,flush=True)
        continue
    worst=min(range(h-1),key=lambda i:hi[i][0]/lo[i][0])
    i=worst
    if hi[i][0]>lo[i][0]:
        print(r,'endpoint separators',*[str(inside(a[0],b[0])) for a,b in zip(lo,hi)],flush=True)
        continue
    sep=inside(hi[i][0],lo[i][0])
    witnesses=[]
    for _,d,m0 in [lo[i],hi[i]]:
        m=m0 or 1000000
        c=finite(d,m)
        ct=counts(c,sep)
        witnesses.append(([(j+1,a) for j,a in enumerate(d) if a!=1],m,ct))
    assert witnesses[0][-1]==(i,h) and witnesses[1][-1]==(i+2,h),(r,i,sep,witnesses)
    print(r,'exact incompatibility: slot',i+1,'t',str(sep),'(nonunit prefix positions/sizes,m,(roots below t,total positive roots))',witnesses,flush=True)
```
