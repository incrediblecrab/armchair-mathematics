```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="quartet57_"))
src = r'''
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt

@lru_cache(None)
def primes(n):
    ans = []
    p = 2
    while p*p <= n:
        if n%p == 0:
            ans.append(p)
            while n%p == 0: n //= p
        p += 1
    if n > 1: ans.append(n)
    return tuple(ans)

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,h=Q
    if x==z:
        if y==-h: return None
        m=F(3*x*x+2*(A+B)*x+A*B,2*y)
    else: m=F(h-y,z-x)
    s=m*m-(A+B)-x-z
    return (s,m*(x-s)-y)

def sq(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def tors(A,B,P):
    # Mazur with full rational 2-torsion: exponent divides 6 or 8.
    D=add(P,P,A,B)
    H=add(D,D,A,B)
    if H is not None and H[1]!=0 and add(H,D,A,B) is not None:
        return None
    S={None,(0,0),(-A,0),(-B,0)}
    def adjoin(P):
        T=list(S); R=P
        while R not in S:
            for U in T: S.add(add(U,R,A,B))
            R=add(R,P,A,B)
    adjoin(P)
    if len(S)==8:
        # The only possible extension is Z/2 x Z/8. Halve an order-4 point.
        for R in tuple(S):
            if R is None or R[1]==0: continue
            x,y=R
            vals=[F(x-e) for e in (0,-A,-B)]
            if not all(map(sq,vals)): continue
            r,s,t=[F(isqrt(z.numerator),isqrt(z.denominator)) for z in vals]
            if r*s*t != -y: r=-r
            h=r*s+r*t+s*t
            U=(x+h,-y-(r+s+t)*h)
            assert add(U,U,A,B)==R
            adjoin(U)
            break
    assert len(S) in (8,12,16)
    return S

def insert(basis,z):
    while z:
        j=z.bit_length()-1
        if j not in basis:
            basis[j]=z
            return
        z ^= basis[j]

def char(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p; v^=1
    if p==2: return v | ((n%8//2)<<1)
    return v | (2 if pow(n%p,(p-1)//2,p)!=1 else 0)

def descent(A,B):
    # Kummer coordinates (x,x+A); off-root signs agree over R.
    gens=[(-1,-1)]+[(p,1) for p in primes(A*B)]+[(1,p) for p in primes(A*(B-A))]
    cons={}; missed=[]
    for p in sorted({2,*primes(A*B*(B-A))}):
        k=3 if p==2 else 2
        e=(0,-A,-B); lb={}
        C=lambda n:char(n,p)
        for j,r in enumerate(e):
            ds=[r-f for f in e]
            ds[j]=ds[(j+1)%3]*ds[(j+2)%3]
            insert(lb,C(ds[0]) | (C(ds[1])<<k))
        def sample(n,den):
            ds=[n-den*f for f in e]
            if 0 not in ds:
                a,b,c=map(C,ds)
                if a^b^c==0: insert(lb,a|(b<<k))
        if p==2:
            for n in range(1,32,2): sample(n,4)
        scale=1
        for j in range((A*B*(B-A)).bit_length()+5):
            if len(lb)==k: break
            for r in e:
                for h in (range(1,16,2) if p==2 else range(1,p)):
                    sample(r+scale*h,1)
                    if len(lb)==k: break
                if len(lb)==k: break
            scale*=p
        if len(lb)!=k:
            missed.append(p)
            continue  # never constrain using an uncertified local image
        col=[C(a)|(C(b)<<k) for a,b in gens]
        for t in range(1,1<<(2*k)):
            if all((t&v).bit_count()%2==0 for v in lb.values()):
                insert(cons,sum(((t&v).bit_count()%2)<<j for j,v in enumerate(col)))
    d=len(gens)-len(cons)-2
    assert d>=0
    return d,tuple(missed)

def canon(I):
    i,j,k,l=sorted(I)
    g=gcd(gcd(j-i,k-i),l-i)
    return ((j-i)//g,(k-i)//g,(l-i)//g),g,i

@lru_cache(None)
def certify(u,v,w):
    # X=uv+uvw*q/(a+i*q), E: Y^2=X(X+A)(X+B).
    A=u*(w-v); B=v*(w-u)
    S=tors(A,B,(u*v,u*v*w))
    if S is None: return ('infinite',)
    d,miss=descent(A,B)
    if d: return ('open',len(S),d,miss)
    slopes=set()
    for R in S:
        if R is None: continue
        t=F(R[0]-u*v,u*v*w)
        if t and all(sq(1+n*t) for n in (u,v,w)): slopes.add(t)
    zero=all(sq(F(n,u)) for n in (v,w))
    return ('zero',len(S),tuple(sorted(slopes)),zero,miss)

def windows(I,N):
    (u,v,w),g,i=canon(I)
    cert=certify(u,v,w)
    if cert[0]!='zero': return None
    wins=[]
    for t in cert[2]:
        hit=tuple(n for n in range(N) if sq(1+F(n-i,g)*t))
        assert set(I)<=set(hit)
        wins.append((t,hit))
    if cert[3]:
        hit=tuple(n for n in range(N) if sq(F(n-i,g*u)))
        assert set(I)<=set(hit)
        wins.append((None,hit))
    return wins
'''
(work/"quartets.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from quartets import *
from collections import Counter
endpoints=[L+R for L in combinations(range(6),2) for R in combinations(range(51,57),2)]
counts=Counter()
for I in endpoints:
    z=certify(*canon(I)[0]); wins=windows(I,57)
    counts[(z[0],z[1:3] if z[0]=='open' else len(wins) if wins is not None else None)]+=1
    if wins and max(len(h) for t,h in wins)>=13: print("WIN",I,wins)
print("workspace",work)
print("225 actual endpoint quartets:",counts)
I=(0,1,51,52)
print("forced N=53 quartet:",I,certify(*canon(I)[0]),windows(I,53))
stats=Counter()
for w in range(3,57):
    for u in range(1,(w+1)//2):
        v=w-u
        if u<v and gcd(u,v)==1:
            z=certify(u,v,w)
            stats[(z[0],z[1],z[2] if z[0]=='open' else len(z[2]))]+=1
print("primitive symmetric quartet catalogue:",stats)
```

