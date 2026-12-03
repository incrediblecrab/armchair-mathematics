```python
from pathlib import Path
from tempfile import mkdtemp
import os, sys
work = Path(mkdtemp(prefix="schett7_", dir=".")).resolve()
os.environ["SC7_WORK"] = str(work)
print("WORK", work, flush=True)
src = r'''
from functools import cache
from fractions import Fraction
from math import comb, gcd, isfinite
import numpy as np

Z = (0,0,0,0)
@cache
def numerator(a,b):
    if a+b==0:
        return {(0,0):1}
    mult = ((0,0,1),(2,0,1),(1,1,4)) if a else ((0,1,1),(2,1,1),(1,0,1))
    v = numerator(a-1,b) if a else numerator(0,b-1)
    out={}
    for (q,h),n in v.items():
        for dq,dh,c in mult:
            key=q+dq,h+dh
            out[key]=out.get(key,0)+n*c
    return out

@cache
def ser(a,b,q,h,extra=0):
    if q<0 or h<0 or h>a+b:
        return 0
    z=2*(a+b)+extra
    if not z:
        return int(q==0 and h==0)
    return sum(c*comb((q-d)//2+z-1,z-1) for (d,e),c in numerator(a,b).items()
               if e==h and d<=q and (q-d)%2==0)

@cache
def ac(k,h,j,r,H):
    l=k+j
    q=r-j
    A=ser(k-h,h+j,q,H)
    if not j:
        return A,0
    E=(2*ser(k-h,h+j-1,q-2,H-1,2)+ser(k-h,h+j-1,q-1,H,2)
       +4*ser(k-h,h+j,q-2,H,1))
    return A,q*A-j*E

@cache
def step(p,r,k,h,l,H):
    j=l-k
    if not 0<=j<=r:
        return 0
    A,C=ac(k,h,j,r,H)
    if not j:
        return A
    e=p+1-2*k
    q=r-j
    if e+q<j:
        return 0
    x=comb(e+q-1,j-1)*(e*A+C)
    assert x%j==0
    return x//j

def base(s,m,k):
    lo=max(1,2*k-1,14+s-m)
    return lo+((s-m-lo)&1)

@cache
def states(s,mpar):
    K=7+s
    return tuple((k,h,n) for k in range(1,K+1)
                 for h in range((s-mpar)&1,k+1,2) for n in range(K-k+1))

def differences(v):
    out=[]
    while v:
        out.append(v[0])
        v=[tuple(b-a for a,b in zip(u,w)) for u,w in zip(v,v[1:])]
    return out

def firstrow(s,r,k,h,p):
    return tuple(step(p,r,k,h,7+s,s+2*j) for j in range(4))

def first(s,r):
    K=7+s
    out=[]
    for k in range(1,K+1):
        p0=base(s,r,k)
        for h in range((s-r)&1,k+1,2):
            out.extend(differences([firstrow(s,r,k,h,p0+2*n) for n in range(K-k+1)]))
    return out

def mixed(grids):
    return [v for col in zip(*grids) for v in differences(list(col))]

def ev(v,x):
    a,b,c,d=v
    n,m=x.numerator,x.denominator
    return ((a*m-b*n)*m+c*n*n)*m-d*n*n*n

def primit(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g else Z

def ratchoices(lo,hi):
    if lo>hi+1e-12 or hi<=0:
        return []
    if not isfinite(hi):
        hi=max(1.,lo*2+1.)
    out=[]
    for q in range(1,501):
        n=max(1,int(np.ceil(lo*q-1e-10)))
        if n<=hi*q+1e-10:
            out.append(Fraction(n,q))
            if len(out)==4:
                break
    out.extend(Fraction(x).limit_denominator(10**8) for x in ((lo+hi)/2,lo,hi))
    return list(dict.fromkeys(t for t in out if t>0))

def separators(rows):
    vv={primit(tuple(v)) for v in rows}
    vv.discard(Z)
    A,B,C,D=0.,float('inf'),0.,float('inf')
    for v in sorted(vv):
        g=list(v)
        while g and not g[-1]:
            g.pop()
        if len(g)<3 or min(g)<0:
            return None
        roots=np.roots([x*(-1)**i/max(g) for i,x in reversed(list(enumerate(g)))])
        if max(abs(x.imag) for x in roots)>1e-7*max(1,max(abs(x.real) for x in roots)):
            return None
        w=sorted(float(x.real) for x in roots)
        if len(w)==2:
            w.append(float('inf'))
        A,B=max(A,w[0]),min(B,w[1])
        C,D=max(C,w[1]),min(D,w[2])
        if A>B+1e-12 or C>D+1e-12:
            return None
    if not vv:
        return Fraction(1,10),Fraction(1)
    for a in ratchoices(A,B):
        if all(ev(v,a)<=0 for v in vv):
            for b in ratchoices(C,D):
                if a<b and all(ev(v,b)>=0 for v in vv):
                    return a,b
    return None

def disc(v):
    a,b,c,d=v
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
'''
(work/"engine.py").write_text(src)
sys.path.insert(0,str(work))
from engine import *
for s in (0,1):
    R=14+s
    print("PARITY",s,flush=True)
    for r in range(1,R):
        print("last",r, "pair",separators(first(s,r)))
    for r0 in (R,R+1):
        rr=range(r0,r0+2*(3*(7+s)+1),2)
        D=mixed([first(s,r) for r in rr])
        print("last",r0,"+2n; mixed vectors",len(D),"pair",separators(D),flush=True)
        if (r0-s)%2==0:
            V=[firstrow(s,r,0,0,0) for r in rr]
            print("single block; difference pair",separators(differences(V)),
                  "first G",V[0],"disc",disc(V[0]),flush=True)
```

