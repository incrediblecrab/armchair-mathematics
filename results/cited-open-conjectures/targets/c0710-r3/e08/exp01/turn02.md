```python
import os, shutil, ctypes.util, json
from collections import Counter
print("Optional arithmetic tools:",[(p,shutil.which(p)) for p in ("gp","sage","mwrank","Magma")], "libpari",ctypes.util.find_library("pari"))
src=r'''
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,isqrt,prod
from itertools import combinations
import json
@lru_cache(None)
def primes(n):
    n=abs(n); l=[]; p=2
    while p*p<=n:
        if n%p==0:
            l.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: l.append(n)
    return tuple(l)
def issq(n): return n>=0 and isqrt(n)**2==n
def sqrtF(x):
    x=F(x)
    return F(isqrt(x.numerator),isqrt(x.denominator)) if issq(x.numerator) and issq(x.denominator) else None
def squarepart(n):
    return isqrt(max(d for d in range(1,n+1) if n%d==0 and issq(d)))
def add(P,Q,u,v):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else: m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y
def mul(n,P,u,v):
    if n<0: return mul(-n,(P[0],-P[1]) if P else None,u,v)
    R=None
    while n:
        if n&1: R=add(R,P,u,v)
        n//=2
        if n: P=add(P,P,u,v)
    return R
@lru_cache(None)
def localtable(p,k):
    M=p**k
    sq=bytearray(M)
    for i in range(M): sq[i*i%M]=1
    z=[(i*i%M,pow(i,4,M)) for i in range(M//2+1)]
    return M,sq,z,z[::p]
def possible(d,A,B,p,k):
    M,sq,z,zp=localtable(p,k)
    a,c=d%M,(B//d)%M; b=A%M
    return any(sq[(a*y+b*x+c)%M] for x,y in z) or any(sq[(c*y+b*x+a)%M] for x,y in zp)
@lru_cache(None)
def sel(A,B):
    candidates=[1]
    for p in primes(B): candidates += [p*x for x in candidates]
    candidates += [-x for x in candidates]
    bad=primes(2*B*(A*A-4*B))
    keep=[]; cert={}
    for d in candidates:
        c=B//d
        if max(d,c)<0 and (A<=0 or A*A-4*B<0):
            cert[d]="R"; continue
        for p in bad:
            if p==2: exps=(3,5,7,9,11)
            else: exps=(1,2,3) if p<=17 else (1,2)
            obstruction=next((k for k in exps if not possible(d,A,B,p,k)),None)
            if obstruction:
                cert[d]=p**obstruction; break
        else: keep.append(d)
    return tuple(sorted(keep)),cert
@lru_cache(None)
def rankbd(u,v):
    choices=[]
    for e in (0,u,v):
        b,c=[z for z in (0,u,v) if z!=e]
        A=3*e-u-v; B=(e-b)*(e-c)
        S=sel(A,B)[0]; D=sel(-2*A,A*A-4*B)[0]
        choices.append((len(S)*len(D),e,S,D))
    return min(choices)
def tors(i,j,k,u,v,o):
    s=isqrt(k*(j-i)//u)
    P=(F(j*k,s*s),F(-i*j*k,s**3))
    pts={add(mul(n,P,u,v),T,u,v) for n in range(o) for T in (None,(0,0),(u,0),(v,0))}
    if len(pts)==8:
        # Only a rational half of an order-four point can enlarge this group.
        for Q in list(pts):
            if Q is None or not Q[1]: continue
            r=[sqrtF(Q[0]-e) for e in (0,u,v)]
            if None in r: continue
            a,b,c=r
            if a*b*c!=-Q[1]: c=-c
            w=a*b+b*c+c*a
            H=(Q[0]+w,-Q[1]-(a+b+c)*w)
            assert add(H,H,u,v)==Q
            pts.update(add(H,Z,u,v) for Z in list(pts))
            break
    return pts
def ratios(t,I):
    # Positive difference; includes a possible zero at min(I).
    z=[j*t.denominator-t.numerator for j in I]
    return min(z)>=0 and all(issq(max(z)*w) for w in z)
def fourcuts():
    rec=json.load(open("mob57_models.json"))
    cuts=[]; stats={}; winners=[]
    for i,j,k,u,v,o in rec:
        if not o: continue
        h,e,S,D=rankbd(u,v)
        stats[h]=stats.get(h,0)+57-k
        if h!=4: continue
        pts=tors(i,j,k,u,v,o)
        good=[]; s2=k*(j-i)//u
        for P in pts:
            if P is None: t=F(0)
            elif s2*P[0]==j*k: continue
            else: t=F(i*j*k,j*k-s2*P[0])
            if ratios(t,(0,i,j,k)): good.append(str(t))
        if not good: cuts.append((i,j,k))
        else: winners.append(((i,j,k),good))
    return cuts,stats,winners
'''
open("moblib.py","w").write(src)
from moblib import fourcuts
cuts,stats,winners=fourcuts()
json.dump(cuts,open("mob57_cuts.json","w"))
print("2-isogeny image-size products (min over roots), placements:",stats)
print("Certified impossible anchored positive-difference four-shapes / placements:",len(cuts),sum(57-k for i,j,k in cuts))
print("Rank-zero finite positive-difference witnesses:",len(winners),winners[:15])
```
