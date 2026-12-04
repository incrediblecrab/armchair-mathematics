```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import gcd, isqrt

# Independently verify the shortest uncovered pattern, without a rank database,
# a Selmer calculation, or the SAT solver that found it.
H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
hits = set(H)
bench = tuple(n for n in range(58) if isqrt(1+24*n)**2 == 1+24*n)
def cap(k):
    if k <= 3: return k
    if k == 4: return 3
    if k == 5: return 4
    return sum(n < k for n in bench)

checks = 0
for k in range(4,53):
    for d in range(1,56//(k-1)+1):
        for i in range(57-(k-1)*d):
            assert sum(i+j*d in hits for j in range(k)) <= cap(k)
            checks += 1
print("H", H, "translated/dilated subwindow checks passed", checks,
      "benchmark indices through index 57", bench, flush=True)

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,h=Q
    if x==z and y==-h: return None
    m=F(3*x*x+2*(A+B)*x+A*B,2*y) if x==z else F(h-y,z-x)
    t=m*m-A-B-x-z
    return t,m*(x-t)-y

def nonintegral_multiple(P,A,B):
    # The integral short Weierstrass model has X=9x+3(A+B), Y=27y.
    # A nonintegral X-coordinate proves infinite order by Nagell-Lutz.
    x,y=P
    assert y*y==x*(x+A)*(x+B)
    R=None
    for k in range(1,25):
        R=add(R,P,A,B)
        if R is None: return None
        X=F(9*R[0]+3*(A+B))
        if X.denominator!=1: return k,X.denominator
    return None

@lru_cache(None)
def verify(u,v,w):
    A,B=u*(w-v),v*(w-u)
    base=(u*v,u*v*w)
    c=nonintegral_multiple(base,A,B)
    if c: return "base",base,c
    for d in range(1,6):
        a,b=A*d*d,B*d*d
        for seq in (range(-b+1,-a),range(1,max(1500,3*b)+1)):
            for n in seq:
                if gcd(n,d)!=1: continue
                z=n*(n+a)*(n+b)
                y=isqrt(z)
                if z!=y*y: continue
                T=(F(n,d*d),F(y,d**3))
                c=nonintegral_multiple(T,A,B)
                if c: return "other",T,c
    raise AssertionError(("uncertified quartet",u,v,w))

stats=Counter()
mult=Counter()
others={}
for i,j,k,l in combinations(H,4):
    g=gcd(j-i,gcd(k-i,l-i))
    key=((j-i)//g,(k-i)//g,(l-i)//g)
    tag,T,(m,den)=verify(*key)
    stats[tag]+=1
    mult[m]+=1
    if tag=="other":
        others[key]=(str(T[0]),str(T[1]),m,den)
print("all quartets",sum(stats.values()),"positive-rank certificates",dict(stats),
      "multiple used for Nagell-Lutz",dict(sorted(mult.items())))
print("distinct non-base certificates (u,v,w): (x,y,m,denominator of X(mP))")
for key,cert in sorted(others.items()): print(key,cert)
```
