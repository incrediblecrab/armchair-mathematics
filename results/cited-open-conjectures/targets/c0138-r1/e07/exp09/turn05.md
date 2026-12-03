```python
from math import gcd, isqrt, prod
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from sympy import factorint, divisors, primerange

# On E_B: Y²=X³+B*X, every nonzero X has a unique signed squarefree
# class t | B. Write X=t*u², Y=t*u*v; then v²=t*u⁴+B/t.
# Negative t are height-bounded, and t=1 splits into two integer factors.
# For t>1 sieve entire Pell orbits, not just small X.
@lru_cache(None)
def sfdiv(n):
    v=[1]
    for p in factorint(n):
        v += [int(p)*a for a in v]
    return tuple(sorted(v))

@lru_cache(None)
def unit(b):
    h=isqrt(b)
    assert h*h!=b
    m,den,a=0,1,h
    p0,p1,q0,q1=0,1,1,0
    while True:
        p0,p1=p1,a*p1+p0
        q0,q1=q1,a*q1+q0
        if p1*p1-b*q1*q1==1:
            return p1,q1
        m=den*a-m
        den=(b-m*m)//den
        a=(h+m)//den

@lru_cache(None)
def seeds(b,N,cap):
    a,e=unit(b)
    # Multiply alpha=x+v*sqrt(b) by +-epsilon^n to balance its two
    # embeddings: sqrt(|N|/epsilon) <= |alpha| <= sqrt(|N|*epsilon).
    # In particular |v|² <= |N|*(a+1)/(2*b). Enumerate a superset.
    V=isqrt(abs(N)*(a+1)//(2*b))
    if V>cap:
        return None
    out=[]
    for v in range(V+1):
        x2=N+b*v*v
        if x2<0:
            continue
        x=isqrt(x2)
        if x*x==x2:
            out.append((x,v))
    return tuple(out)

localmods=(64,81,25,49,121,169,289,361,529,841,961)
squares={m:{i*i%m for i in range(m)} for m in localmods}
fourths={m:{pow(i,4,m) for i in range(m)} for m in localmods}

def locally_ruled_out(t,B):
    return any(not any((t*a+B//t)%m in squares[m] for a in fourths[m])
               for m in localmods)

periodbase=2**7*3**3*5*7
sievemods=(64,81,25,49,121,169,*tuple(primerange(17,250)))
@lru_cache(None)
def sqclasses(m,t,copr):
    return {(t*u*u)%m for u in range(m) if gcd(u,gcd(m,copr))==1}

@lru_cache(None)
def repmask(f,pattern):
    # Tile the little-endian bit mask with exact integer arithmetic.
    return pattern*(((1<<periodbase)-1)//((1<<f)-1))

def orbitmask(b,t,copr,x0,v0):
    a,e=unit(b)
    out=(1<<periodbase)-1
    for m in sievemods:
        am,em,bem=a%m,e%m,(b*e)%m
        x,v=x0%m,v0%m
        good=sqclasses(m,t,copr)
        idx=[]
        i=0
        while True:
            if x in good:
                idx.append(i)
            x,v=(am*x+bem*v)%m,(em*x+am*v)%m
            i+=1
            if (x,v)==(x0%m,v0%m):
                break
        f=gcd(i,periodbase)
        allowed={j%f for j in idx}
        if len(allowed)!=f:
            out &= repmask(f,sum(1<<j for j in allowed))
        if not out:
            break
    return out

pairs=[(h,d) for h in (2,3,5,7,10,13,17,29)
       for d in range(-31,32) if d and gcd(h,d)==1]+[(29,52)]
full={}
known={}
stats=Counter()
proofkind=Counter()
projections=Counter()
proj_pairs=[]
rank_positive=set()
for B in sorted({-h*h*d for h,d in pairs}):
    pts={(0,0)}
    unsolved=[]
    for t0 in sfdiv(abs(B)):
        t=-t0
        if B<0:
            # b*v²=X²+B <= 0, so |X|<=sqrt(-B).
            for u in range(1,1+isqrt(isqrt(-B)//t0)):
                w=t*u**4+B//t
                if w>=0 and isqrt(w)**2==w:
                    X,Y=t*u*u,t*u*isqrt(w)
                    pts.update(((X,Y),(X,-Y)))
        t=t0
        if t==1:
            for a0 in divisors(abs(B)):
                for a in (int(a0),-int(a0)):
                    c=B//a
                    if (c-a)%2:
                        continue
                    X,v=(c-a)//2,(a+c)//2
                    if X>0 and isqrt(X)**2==X:
                        Y=isqrt(X)*v
                        pts.update(((X,Y),(X,-Y)))
            continue
        if locally_ruled_out(t,B):
            proofkind["local quartic obstruction"]+=1
            continue
        S=seeds(t,-B,30000)
        if S is None:
            unsolved.append(t)
            continue
        # Both x signs suffice; flipping the sign of v conjugates the
        # orbit, which reverses its integer index and preserves x.
        if any(orbitmask(t,t,1,sg*x,v) for x,v in S for sg in (-1,1)):
            unsolved.append(t)
        else:
            proofkind["all Pell orbits eliminated" if S else "empty Pell seed list"]+=1
    assert all(Y*Y==X**3+B*X for X,Y in pts)
    known[B]=tuple(sorted(pts))
    if not unsolved:
        full[B]=known[B]
        if any(Y and (4*B**3)%(Y*Y) for X,Y in pts):
            rank_positive.add(B)

for h,d in pairs:
    B=-h*h*d
    if B in full:
        stats["pairs with complete elliptic list"]+=1
        stats["such pairs with positive rank certified by Nagell-Lutz"]+=B in rank_positive
        stats["eligible points from complete list"]+=sum(
            X>0 and Y>0 and X%h==0 and isqrt(X//h)**2==X//h and isqrt(X//h)>=2
            and Y%(h*h*isqrt(X//h))==0 and gcd(X//h,abs(d)*h)==1
            for X,Y in full[B])
    # Projection-only version: x=z², x²-h*y²=d. It often eliminates
    # the only relevant square class even when E has unresolved classes.
    S=seeds(h,d,30000)
    assert S is not None
    alive=sum(bool(orbitmask(h,1,h*abs(d),sg*x,y))
              for x,y in S for sg in (-1,1))
    projections["all signed representative branches (overlaps possible)"]+=2*len(S)
    projections["non-eliminated branches"]+=alive
    if not alive:
        proj_pairs.append((h,d))
        projections["pairs eliminated at all heights"]+=1
    else:
        projections["pairs with a surviving orbit"]+=1
print("Integral-class certificates",dict(proofkind))
print("Complete distinct curves",len(full),"including proven positive rank",len(rank_positive))
print("Per signed pair",dict(stats),"exact-list SHA256",
      sha256(repr(sorted(full.items())).encode()).hexdigest())
print("Examples of full positive-rank lists",[(B,full[B]) for B in sorted(rank_positive)[:4]])
print("Independent all-height primitive-projection sieve",dict(projections))
print("Eliminated pair counts by H",sorted(Counter(h for h,d in proj_pairs).items()))
print("Survivors H=5",[d for h,d in pairs if h==5 and (h,d) not in proj_pairs])
assert (5,1) not in proj_pairs and (29,52) not in proj_pairs
```
