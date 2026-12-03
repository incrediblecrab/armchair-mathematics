```python
from math import gcd, isqrt, prod
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from sympy import factorint, divisors, integer_nthroot

# For d>0 put H^3*d = D*C^2, D squarefree. An integral point gives
# alpha=Y+C*sqrt(-D), Norm(alpha)=X^3. An inert or ramified prime ideal
# has exponent divisible by 3 in (alpha), by the norm identity. At a split
# prime the same holds unless both conjugate ideals divide (alpha); that
# prime must divide 2*C*D and X. Primes dividing D are not split.
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(n).items())

@lru_cache(None)
def class_data(D):
    disc = -D if D%4==3 else -4*D
    h = 0
    for a in range(1,1+isqrt((-disc)//3)):
        for b in range(-a+((-a-disc)%2),a+1,2):
            c,r = divmod(b*b-disc,4*a)
            if r or c<a or (b<0 and (abs(b)==a or a==c)):
                continue
            h += gcd(a,gcd(b,c))==1
    assert h>0
    return disc,h

def split(p,disc):
    if p==2:
        return disc%8==1
    return pow(disc%p,(p-1)//2,p)==1

@lru_cache(None)
def cube_points(D,C):
    # If 3 does not divide the class number, a principal ideal cube has
    # a principal cube root. For D!=3 every unit is a cube. Thus alpha
    # itself is a cube, gamma^3, gamma=(u+v*sqrt(-D))/2. In particular
    # v divides 8*C, so THIS enumeration has no height cutoff.
    pts=set()
    for w in divisors(8*C):
        for v in (int(w),-int(w)):
            u2,r=divmod(8*C//v+D*v*v,3)
            if u2<0 or r:
                continue
            u=isqrt(u2)
            if u*u!=u2:
                continue
            X,rx=divmod(u*u+D*v*v,4)
            Y,ry=divmod(u*(u*u-3*D*v*v),8)
            if not rx and not ry and Y*Y+D*C*C==X**3:
                pts.update(((X,Y),(X,-Y)))
    return tuple(sorted(pts))

def cf(p,q,k,s):
    if q==1:
        return (2*p-1)**s<k*2**s and k<(p+1)**s
    b=pow(p,-1,q)
    a=(p*b-1)//q
    return (p+a)**s<k*(q+b)**s and k*(2*q-b)**s<(2*p-a)**s

assert [class_data(D)[1] for D in (1,2,3,5,7,23,31,47,59)]==[1,1,1,2,1,3,3,5,3]
stats=Counter()
full={}
partial=Counter()
positive_rank=set()
listlens=Counter()
scores=defaultdict(list)
exceptional=[]
for H in range(2,101):
    if any(e!=1 for _,e in fac(H)):
        continue
    for d in range(1,1+min(1000,10**7//H**3)):
        B=H**3*d
        F=fac(B)
        D=prod(l for l,e in F if e%2)
        C=prod(l**(e//2) for l,e in F)
        disc,cl=class_data(D)
        if D==3 or cl%3==0:
            continue
        bad=tuple(l for l,e in fac(2*C) if split(l,disc))
        pts=cube_points(D,C)
        if not bad:
            stats["signed pairs with complete full lists"]+=1
            full[-B]=pts
            listlens[len(pts)]+=1
            if any(Y and (27*B*B)%(Y*Y) for X,Y in pts):
                positive_rank.add(-B)
        if gcd(H,d)>1:
            continue
        # For a primitive projection X=H*p^r, p is coprime to H*d.
        # A split odd prime dividing C must divide d, not H, since
        # each prime dividing H appears to odd exponent in H^3*d.
        left=[l for l in bad if d%l]
        assert not left or left==[2] and H%2 and d%2
        coverage="odd p only" if left else "all p"
        partial[coverage]+=1
        for X,Y in pts:
            if X%H or Y<=0 or Y%(H*H):
                continue
            z,y=X//H,Y//(H*H)
            for r in range(2,z.bit_length()):
                p,ok=integer_nthroot(z,r)
                if not ok:
                    continue
                p,s=int(p),3*r
                if p%2==0 and left:
                    continue
                T=H*y*y
                assert p**s-T==d
                if gcd(p,T)!=1:
                    continue
                q=prod(l**(e//s) for l,e in fac(T))
                k=T//q**s
                if k<2:
                    continue
                P=d*p*k*q
                R=Fraction(T*T,P**3)
                rec=(R,(H,d,D,C,X,Y,p,s,q,k,T,P))
                scores["projected"].append(rec)
                if cf(p,q,k,s):
                    scores["CF"].append(rec)
                    if q>1:
                        scores["CF q>=2"].append(rec)
                if R>=1 or z>10**10:
                    exceptional.append(rec)
print("Mordell negative-constant descent:",dict(stats),
      "distinct complete original curves",len(full),
      "pair-weighted list lengths",sorted(listlens.items()))
print("Complete curves with a Nagell-Lutz infinite-order witness:",len(positive_rank))
print("Primitive coprime-(H,d) projection coverage, unbounded:",dict(partial))
print("Complete-list SHA256",sha256(repr(sorted(full.items())).encode()).hexdigest())
print("Largest X from a complete list:",
      max((X,B,Y) for B,pts in full.items() for X,Y in pts))
print("Example complete positive-rank lists:",
      [(B,full[B]) for B in sorted(positive_rank,reverse=True)[:3]])
for key,vals in scores.items():
    print(key,len(vals),"maximum (R,(H,d,D,C,X,Y,p,s,q,k,M,P))",max(vals))
print("Wins or projections outside turn-1 box:",exceptional)
```
