```python
from math import gcd, isqrt, prod
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import numpy as np
from sympy import factorint, divisors, integer_nthroot, primerange

# Negative d: Y^2-D*C^2=X^3 in a REAL quadratic field.
# Certify absence of 3-torsion in the ordinary class group using Minkowski,
# and explicitly test the two nontrivial unit classes modulo cubes.
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(n).items())

def split(p,disc):
    return disc%8==1 if p==2 else pow(disc%p,(p-1)//2,p)==1

def coords(D,a,b):
    if D%4==1:
        return None if (a-b)%2 else ((a-b)//2,b)
    return None if a%2 or b%2 else (a//2,b//2)

@lru_cache(None)
def field(D):
    disc=D if D%4==1 else 4*D
    eps=None
    for b in range(1,501):
        for norm in (-1,1):
            a2=D*b*b+4*norm
            if a2<=0: continue
            a=isqrt(a2)
            if a*a!=a2 or coords(D,a,b) is None: continue
            # If epsilon were a cube, the trace t of its cube root
            # would satisfy t^3-3*norm*t=a.
            r=int(integer_nthroot(a,3)[0])
            if not any(t**3-3*norm*t==a for t in range(max(1,r-3),r+4)):
                eps=(a,b)
                break
        if eps: break
    if eps is None: return
    for p in primerange(2,isqrt(disc)//2+1):
        if not split(p,disc): continue
        # A primitive element of norm +-p^(1,2,4) principalizes a
        # power of ONE of the split prime ideals. Ramified ideals have
        # class order <=2, and inert prime ideals are principal.
        ok=False
        for e in (1,2,4):
            for v in range(1,301):
                for v0 in (4*p**e,-4*p**e):
                    u2=D*v*v+v0
                    if u2<0: continue
                    u=isqrt(u2)
                    if u*u!=u2: continue
                    c=coords(D,u,v)
                    if c is not None and (c[0]%p or c[1]%p):
                        ok=True
                        break
                if ok: break
            if ok: break
        if not ok: return
    return eps

mods=(64,81,49,13,19,31,37,43)
@lru_cache(None)
def unit_res(D):
    a,b=field(D)
    e,f=coords(D,a,b)
    S,T=((D-1)//4,1) if D%4==1 else (D,0)
    out=[]
    for m in mods:
        x=np.arange(m,dtype=np.int64)[:,None]
        y=x.T
        # omega^2=S+T*omega. Compute the omega coefficient of
        # epsilon*(x+y*omega)^3, reducing coefficients first.
        coeff=[f,3*(e+T*f),3*S*f+3*T*(e+T*f),
               S*T*f+(S+T*T)*(e+T*f)]
        a0,a1,a2,a3=(c%m for c in coeff)
        vals=(((a0*x+a1*y)*x+a2*y*y)*x+a3*y**3)%m
        out.append(frozenset(map(int,np.unique(vals))))
    return tuple(out)

@lru_cache(None)
def cubepts(D,C):
    pts=set()
    for w in divisors(8*C):
        for v in (int(w),-int(w)):
            u2,r=divmod(8*C//v-D*v*v,3)
            if u2<0 or r: continue
            u=isqrt(u2)
            if u*u!=u2: continue
            X,rx=divmod(u*u-D*v*v,4)
            Y,ry=divmod(u*(u*u+3*D*v*v),8)
            if not rx and not ry and Y*Y-D*C*C==X**3:
                pts.update(((X,Y),(X,-Y)))
    return tuple(sorted(pts))

def cf(p,q,k,s):
    if q==1: return (2*p-1)**s<k*2**s and k<(p+1)**s
    b=pow(p,-1,q)
    a=(p*b-1)//q
    return (p+a)**s<k*(q+b)**s and k*(2*q-b)**s<(2*p-a)**s

stats=Counter()
partial=Counter()
full={}
lengths=Counter()
posrank=set()
scores=defaultdict(list)
examples=[]
for H in range(2,101):
    if any(e!=1 for _,e in fac(H)): continue
    for w in range(1,1+min(1000,10**7//H**3)):
        B=H**3*w
        F=fac(B)
        D=prod(p for p,e in F if e%2)
        C=prod(p**(e//2) for p,e in F)
        if D==1 or field(D) is None: continue
        stats["class and unit certified"]+=1
        disc=D if D%4==1 else 4*D
        bad=[p for p,e in fac(2*C) if split(p,disc)]
        target=C*(2 if D%4==1 else 1)
        # Conjugation followed by negation preserves C and changes
        # epsilon into epsilon^(-1) up to sign, itself a cube.
        obstruct=any(target%m not in V for m,V in zip(mods,unit_res(D)))
        if not bad and obstruct:
            pts=cubepts(D,C)
            full[B]=pts
            stats["pairs with complete full lists"]+=1
            lengths[len(pts)]+=1
            if any(Y and (27*B*B)%(Y*Y) for X,Y in pts): posrank.add(B)
        if gcd(H,w)!=1: continue
        left=[l for l in bad if w%l]
        assert not left or left==[2] and H%2 and w%2
        if not obstruct:
            # At odd l|H the rational part Y=0 mod l and l|D imply
            # l|u for gamma=(u+v*sqrt(D))/2. In the sqrt coefficient
            # of epsilon*gamma^3 this gives 16*C/l=a*(D/l)*v^3 mod l.
            a,b=field(D)
            obstruct=any(16*(C//l)%l not in
                         {(a*(D//l)*v**3)%l for v in range(l)}
                         for l,e in fac(H) if l%3==1)
        if not obstruct: continue
        scope="only odd p" if left else "all p"
        partial[scope]+=1
        for X,Y in cubepts(D,C):
            if X<4*H or X%H or Y<=0 or Y%(H*H): continue
            z,y=X//H,Y//(H*H)
            for r in range(2,z.bit_length()):
                p,ok=integer_nthroot(z,r)
                if not ok: continue
                p,s=int(p),3*r
                if left and p%2==0: continue
                T=H*y*y
                assert p**s-T==-w
                if gcd(p,T)!=1: continue
                q=prod(l**(e//s) for l,e in fac(T))
                k=T//q**s
                if k<2: continue
                P=w*p*k*q
                R=Fraction(p**(2*s),P**3)
                rec=(R,(H,-w,D,C,X,Y,p,s,q,k,p**s,P))
                scores["projected"].append(rec)
                if cf(p,q,k,s):
                    scores["CF"].append(rec)
                    if q>1: scores["CF q>=2"].append(rec)
                if R>=1 or z>10**10: examples.append(rec)
print("Negative-d real quadratic descent",dict(stats))
print("Distinct certified complete Mordell curves",len(full),
      "including certified positive rank",len(posrank),"pair-weighted lengths",sorted(lengths.items()))
print("Complete lists SHA256",sha256(repr(sorted(full.items())).encode()).hexdigest())
print("Examples",[(B,full[B]) for B in sorted(posrank)[:4]])
print("Unbounded primitive projections",dict(partial))
for key,lst in scores.items(): print(key,len(lst),"max",max(lst))
print("Wins or points outside turn-1 box",examples)
```
