```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
import numpy as np
from sympy import factorint

# Test for a Demjanenko-Manin classification: two different four-hit
# projections of ONE five-pattern may land on the SAME rank-one curve.
# Both x-coordinates are fractional-linear functions of t. Consequently
# their naive heights differ by a computable constant, while on a cyclic
# Mordell-Weil lattice canonical heights grow as squares of integers.
qbits=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits|=int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
four=set();j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1:continue
        A,B=b*(d-c),c*(d-b);u=(d-b-c)**2
        if u:
            n=(u*u-16*A*B)**2
            den=16*u*(u+4*A)*(u+4*B)
            if n and 4*n!=u*den:continue
        if qbits>>j&1:four.add((b,c,d))
        j+=1
assert j==499 and len(four)==235
old={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
     (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
def known(S):
    for T in combinations(S,4):
        h=T[0];g=gcd(*(i-h for i in T[1:]))
        if tuple((i-h)//g for i in T[1:]) in four:return True
    return S in old

@lru_cache(None)
def fac(n):return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())
@lru_cache(None)
def ds(n):
    v=[1,-1]
    for p,e in fac(n):v += [p*k for k in v]
    return v
@lru_cache(None)
def local(p,m):
    r=np.arange(m,dtype=np.int64)**2%m
    s=np.zeros(m,dtype=bool);s[r]=True;v=r[::p]
    return r*r%m,r,v*v%m,v,s
@lru_cache(None)
def image(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    out=[]
    for D in ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b):continue
        for p,m in [(2,256)]+[(p,p*p) for p in sorted(ps)]:
            u4,u2,v4,v2,s=local(p,m)
            e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()):break
        else:out.append(D)
    return tuple(out)
@lru_cache(None)
def rank_bound(A,B):
    candidates=[]
    for h in (0,-A,-B):
        r,s=[h-z for z in (0,-A,-B) if h!=z]
        a,b=r+s,r*s
        I=image(a,b);J=image(-2*a,a*a-4*b)
        size=len(I)*len(J)
        candidates.append((size.bit_length()-3,a,b,I,J))
    return min(candidates)

def primitive(m):
    g=gcd(*m)
    return tuple(v//g for v in m)
def compose(x,y):
    a,b,c,d=x;e,f,g,h=y
    return primitive((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
def adj(m):
    a,b,c,d=m
    return d,-b,-c,a
def norm(m):
    a,b,c,d=m
    return max(abs(a)+abs(b),abs(c)+abs(d))
def proj(T):
    h=T[0];b,c,d=(i-h for i in T[1:])
    A,B=b*(d-c),c*(d-b)
    s=1
    for p,e in fac(gcd(A,B)):s*=p**(e//2)
    # x=bc/s^2 * (1+(h+d)t)/(1+h*t)
    return (A//(s*s),B//(s*s)),primitive((b*c*(h+d),b*c,s*s*h,s*s))
priority=[(0,3,4,10,13),(0,1,4,10,14),(0,1,2,11,12),(0,1,6,12,13),
          (0,1,2,5,7),(0,1,5,12,13),(0,1,2,12,13),(0,1,4,11,14),
          (0,1,4,12,13),(0,1,5,11,12),(0,1,7,10,12),(0,3,4,10,14),
          (0,3,4,10,15),(0,1,2,11,15),(0,1,4,10,11),(0,1,10,11,14),
          (0,1,11,12,15),(0,2,11,12,15),(0,2,5,12,15),(0,1,2,5,12),
          (0,1,5,11,15),(0,1,3,6,8),(0,1,5,12,16),(0,3,6,13,16),
          (0,2,3,7,11),(0,1,2,5,15),(0,2,3,4,14),(0,1,4,6,11)]
repeated={}; hist=Counter()
for r in combinations(range(1,19),4):
    S=(0,)+r
    if gcd(*r)!=1 or S>tuple(S[-1]-v for v in S[::-1]) or known(S):continue
    groups=defaultdict(list)
    for T in combinations(S,4):
        E,M=proj(T)
        groups[E].append((T,M))
    options=[]
    for E,items in groups.items():
        if len(items)<2:continue
        ub,*_=rank_bound(*E)
        for (T,M),(U,N) in combinations(items,2):
            R=compose(N,adj(M))
            K=max(norm(R),norm(adj(R)))
            # Exclude an accidental identity of maps up to elliptic
            # 2-torsion or sign. In fact each ratio above uses only the
            # FIRST and LAST offsets, so check x_2 as well as x_1.
            A,B=E
            translations=[(1,0,0,1)]
            for h in (0,-A,-B):
                p,q=[h-z for z in (0,-A,-B) if h!=z]
                translations.append((h,p*q-h*h,1,-h))
            if any(all(r*s0==s*r0 for r,s in zip(R,V))
                   for V in translations for r0,s0 in [next(((r,s) for r,s in zip(R,V) if s), (0,1))]):
                hist["dependent maps rejected"]+=1
                continue
            options.append((ub,K,E,T,U,R,M,N))
    if options:
        repeated[S]=min(options)
        hist["classes, best rank bound "+str(repeated[S][0])]+=1
print("Common-curve census:",dict(hist))
sol=[(S,row) for S,row in repeated.items() if row[0]<=1]
print("High-priority classes with a common rank-at-most-one model:",
      [(S,repeated[S][:3]) for S in priority if S in repeated and repeated[S][0]<=1])
print("All eligible primitive reflection classes:",[S for S,row in sol])
print("Best small-height candidates: S | K in H(x2)/H(x1) in [1/K,K] | E | "
      "quartets | x2 as Mobius(x1) | descent (rank bound,a,b,I,J)")
for S,(_,K,E,T,U,R,M,N) in sorted(sol,key=lambda v:(v[1][1]*max(v[1][2]),v[0]))[:20]:
    print(S,K,E,T,U,R,rank_bound(*E))

# Independent point certificate showing the chosen common model has
# positive rank: if 2P is not of orders 1,2,3,4, Mazur forces P to be
# nontorsion (full rational E[2]). Use t=0; y=bc*d before rescaling.
def add(P,Q,A,B):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and y==-v:return None
    k=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
    z=k*k-(A+B)-x-u
    return z,k*(x-z)-y
def constant_point(M,E):
    x=F(M[1],M[3]);A,B=E
    y=x*(x+A)*(x+B)
    assert isqrt(y.numerator)**2==y.numerator and isqrt(y.denominator)**2==y.denominator
    return x,F(isqrt(y.numerator),isqrt(y.denominator))
positive=0
for S,(_,K,E,T,U,R,M,N) in sol:
    for m in (M,N):
        P=constant_point(m,E)
        Q=add(P,P,*E);V=None
        for k in range(1,5):
            V=add(V,Q,*E)
            if V is None:break
        else:
            positive+=1;break
print("Eligible classes with rank exactly one certified by constant points:",positive)
```
