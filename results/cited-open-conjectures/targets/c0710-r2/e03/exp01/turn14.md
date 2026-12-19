```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt

def canon(t):
    g = gcd(*(j-t[0] for j in t))
    v = tuple((j-t[0])//g for j in t)
    return min(v, tuple(v[-1]-j for j in reversed(v)))

P5 = sorted({canon((0,*c)) for c in combinations(range(1,19),4)})
P4 = sorted({canon(t) for p in P5 for t in combinations(p,4)})

def add(P,T,B,C):
    if P is None: return T
    if T is None: return P
    x,y=P; u,v=T
    if x==u and y==-v: return None
    m = (3*x*x+2*(B+C)*x+B*C)/(2*y) if x==u else (y-v)/(x-u)
    w = m*m-B-C-x-u
    return w,m*(x-w)-y

def infinite(P,B,C):
    # Full rational 2-torsion: every torsion order divides 6 or 8.
    P2=add(P,P,B,C)
    P3=add(P2,P,B,C)
    P4=add(P2,P2,B,C)
    return add(P3,P3,B,C) is not None and add(P4,P4,B,C) is not None

def sfdiv(n):
    v=[1]
    k=2
    while k*k<=n:
        if n%k==0:
            while n%k==0: n//=k
            v += [k*d for d in v]
        k+=1
    if n>1: v += [n*d for d in v]
    return v

def curve(t):
    _,b,c,d=t
    return b*(d-c), c*(d-b)

pos={}
for t in P4:
    _,b,c,d=t
    B,C=curve(t)
    P=(F(b*c),F(b*c*d))
    if infinite(P,B,C):
        pos[t]=P
print("Positive rank from the constant-section point:",len(pos),flush=True)

# Resolve the 18 quartets left undecided by the turn-10 rank test, if
# possible, using explicit non-torsion points rather than a rank heuristic.
@lru_cache(None)
def square_residues(m):
    return {i*i%m for i in range(m)}

def find_point(t, max_s, max_k):
    B,C=curve(t)
    forbidden=set()
    for s in range(1,max_s+1):
        ss=s*s
        for d in sfdiv(B*C):
            if gcd(d,s)!=1: continue
            for sign in (1,-1):
                lo=1 if sign==1 else isqrt((B*ss)//d)+1
                hi=max_k if sign==1 else min(max_k,isqrt((C*ss-1)//d))
                for k in range(lo,hi+1):
                    if gcd(k,s)!=1: continue
                    n=sign*d*k*k
                    w=n*(n+B*ss)*(n+C*ss)
                    if w<=0 or w%64 not in square_residues(64) or w%63 not in square_residues(63):
                        continue
                    y=isqrt(w)
                    if y*y!=w: continue
                    x=F(n,ss)
                    if x in forbidden: continue
                    P=x,F(y,s**3)
                    assert P[1]**2==x*(x+B)*(x+C)
                    if infinite(P,B,C): return P
                    forbidden.add(x)
    return None

other={}
for ms,mk in [(1,300),(8,200),(32,650)]:
    for t in P4:
        if t in pos or t in other: continue
        P=find_point(t,ms,mk)
        if P is not None: other[t]=P
    print("Denominator/numerator-root limits:",ms,mk,
          "additional certified positive-rank quartets:",len(other),flush=True)
    if len(other)==18: break
assert len(other)<=18
print("Additional certificates (quartet,x,y):")
for t,(x,y) in sorted(other.items()):
    print(t,str(x),str(y))
positive=pos.keys()|other.keys()
allpos={p for p in P5 if all(canon(t) in positive for t in combinations(p,4))}
print("Five-classes with all five quartet ranks certified positive:",len(allpos),
      "; by span:",sorted(Counter(p[-1] for p in allpos).items()))
print("Full quartet-rank-zero classification frontier exact:",len(positive)+34==len(P4))
S=(0,1,2,11,18,23,28,31,38,45,54,55,56)
short=Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
assert set(short)<=allpos
print("Bottleneck still avoids every short class treatable by a rank-zero quartet:",S,short)
```
