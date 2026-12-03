```python
from math import gcd, isqrt, prod
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
import numpy as np
from sympy import factorint, divisors, integer_nthroot

# Finish additional positive-d Mordell curves, this time allowing 3-torsion
# in the imaginary quadratic class group and the exceptional units for D=3.
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(n).items())

def order(D):
    T=int(D%4==3)
    return (-(D+1)//4 if T else -D),T

def coords(t,w,T):
    # (t+w*sqrt(-D))/2 in the integral basis (1,omega).
    if T:
        return None if (t-w)%2 else ((t-w)//2,w)
    return None if (t%2 or w%2) else (t//2,w//2)

@lru_cache(None)
def twists(D):
    S,T=order(D)
    disc=T*T+4*S
    forms=[]
    for a in range(1,1+isqrt((-disc)//3)):
        for b in range(-a+((disc+a)%2),a+1,2):
            c,r=divmod(b*b-disc,4*a)
            if r or c<a or (b<0 and (abs(b)==a or a==c)) or gcd(a,gcd(b,c))!=1:
                continue
            forms.append((a,b))
    h=len(forms)
    if h%3 and D!=3:
        return None
    out=set()
    tors=0
    for a,b in forms:
        # A=(a,g+omega) is an integral ideal of norm a. Its cube
        # has index a^3 and the following four Z-module generators.
        g=(b-T)//2
        n=a**3
        j,k=g*g+S,2*g+T
        gens=((n,0),(a*a*g,a*a),(a*j,a*k),(j*g+S*k,j+(g+T)*k))
        assert gcd(*(abs(x*v-u*y) for x,y in gens for u,v in gens))==n
        found=False
        for w0 in range(isqrt(4*n//D)+1):
            t2=4*n-D*w0*w0
            t=isqrt(t2)
            if t*t!=t2: continue
            for w in {w0,-w0}:
                c=coords(t,w,T)
                if c is None: continue
                e,f=c
                if any((x*f-y*e)%n for x,y in gens): continue
                # delta generates A^3 by membership and equality of norms.
                found=True
                if (a,t,w)!=(1,2,0):
                    out.add((a,t,abs(w)))
        tors+=found
    v=tors
    while v%3==0 and v: v//=3
    assert v==1 and h%tors==0 and (h%3!=0 or tors>=3)
    return h,tors,tuple(sorted(out))

assert twists(23)[:2]==(3,3) and twists(3)==(1,1,((1,1,1),))

# If (alpha)=I^3 for alpha=Y+C*sqrt(-D), select a reduced ideal A
# in the inverse class of I; IA=(beta). Then a^3 alpha=delta*beta^3
# where (delta)=conjugate(A)^3. All reduced classes and unit multiples
# are included above. Changing signs and conjugating may change the sign
# of Y, but preserves the existence of a point with this C.
mods=(9,7,13,19,27,37,8,49,31,43,61,64,81,67,73,97,109,127)
@lru_cache(None)
def grid(m):
    x=np.arange(m,dtype=np.int64)[:,None]
    y=x.T
    return tuple(u%m for u in (x**3,x*x*y,x*y*y,y**3))

@lru_cache(None)
def coeffmask(m,c0,c1,c2,c3):
    v0,v1,v2,v3=grid(m)
    vals=(c0*v0+c1*v1+c2*v2+c3*v3)%m
    return sum(1<<int(i) for i in np.flatnonzero(np.bincount(vals.ravel(),minlength=m)))

def obstruct(D,C,tw):
    a,t,w=tw
    S,T=order(D)
    e,f=coords(t,w,T)
    cs=(f,3*(e+T*f),3*S*f+3*T*(e+T*f),S*T*f+(S+T*T)*(e+T*f))
    target=(1+T)*a**3*C
    for m in mods:
        if not (coeffmask(m,*(i%m for i in cs))>>(target%m))&1:
            return True
    return False

def primitive_obstruct(D,C,H,tw):
    a,t,w=tw
    for l,_ in fac(H):
        if l%3!=1 or a%l==0: continue
        assert D%l==0 and C%l==0 and t%l!=0
        # Trace(alpha)=2Y vanishes modulo l. In beta=(u+v*sqrt(-D))/2
        # this forces l|u. The sqrt coefficient modulo l^2 then gives
        # 16*a^3*C/l = -t*(D/l)*v^3 modulo l.
        if (16*a**3*(C//l))%l not in {(-t*(D//l)*v**3)%l for v in range(l)}:
            return True
    return False

@lru_cache(None)
def basepoints(D,C):
    pts=set()
    for v0 in divisors(8*C):
        for v in (int(v0),-int(v0)):
            u2,r=divmod(8*C//v+D*v*v,3)
            if r or u2<0: continue
            u=isqrt(u2)
            if u*u!=u2: continue
            X,rx=divmod(u*u+D*v*v,4)
            Y,ry=divmod(u*(u*u-3*D*v*v),8)
            if not rx and not ry and X**3==Y*Y+D*C*C:
                pts.update(((X,Y),(X,-Y)))
    return tuple(sorted(pts))

def cf(p,q,k,s):
    if q==1: return (2*p-1)**s<k*2**s and k<(p+1)**s
    b=pow(p,-1,q)
    a=(p*b-1)//q
    return (p+a)**s<k*(q+b)**s and k*(2*q-b)**s<(2*p-a)**s

stats=Counter()
partial=Counter()
lengths=Counter()
torshist=Counter()
full={}
posrank=set()
scores=defaultdict(list)
exceptional=[]
for H in range(2,101):
    if any(e!=1 for _,e in fac(H)): continue
    for d in range(1,1+min(1000,10**7//H**3)):
        B=H**3*d
        F=fac(B)
        D=prod(p for p,e in F if e%2)
        C=prod(p**(e//2) for p,e in F)
        info=twists(D)
        if info is None: continue
        h,tors,tw=info
        S,T=order(D)
        disc=T*T+4*S
        bad=[p for p,e in fac(2*C) if
             (disc%8==1 if p==2 else pow(disc%p,(p-1)//2,p)==1)]
        stats["new signed pairs considered"]+=1
        torshist[tors]+=1
        survivors=[v for v in tw if not obstruct(D,C,v)]
        if not survivors and not bad:
            pts=basepoints(D,C)
            full[-B]=pts
            stats["pairs with certified complete integral lists"]+=1
            lengths[len(pts)]+=1
            if any(Y and (27*B*B)%(Y*Y) for X,Y in pts): posrank.add(-B)
        if gcd(H,d)!=1: continue
        left=[l for l in bad if d%l]
        assert not left or left==[2] and H%2 and d%2
        if not all(primitive_obstruct(D,C,H,v) for v in survivors): continue
        partial["odd p only" if left else "all p"]+=1
        for X,Y in basepoints(D,C):
            if X<4*H or X%H or Y<=0 or Y%(H*H): continue
            z,y=X//H,Y//(H*H)
            for r in range(2,z.bit_length()):
                p,ok=integer_nthroot(z,r)
                if not ok: continue
                p,s=int(p),3*r
                if left and p%2==0: continue
                V=H*y*y
                assert p**s-V==d
                if gcd(p,V)!=1: continue
                q=prod(l**(e//s) for l,e in fac(V))
                k=V//q**s
                if k<2: continue
                P=d*p*k*q
                R=Fraction(V*V,P**3)
                rec=(R,(H,d,D,X,Y,p,s,q,k,V,P))
                scores["all"].append(rec)
                if cf(p,q,k,s):
                    scores["CF"].append(rec)
                    if q>1: scores["CF q>=2"].append(rec)
                if R>=1 or z>10**10: exceptional.append(rec)
print("Additional imaginary-class descent:",dict(stats),"3-torsion orders per pair",dict(torshist))
print("Distinct full lists",len(full),"including proven positive rank",len(posrank),
      "pair-weighted lengths",sorted(lengths.items()))
print("Full lists SHA256",sha256(repr(sorted(full.items())).encode()).hexdigest())
print("Examples",[(B,full[B]) for B in sorted(posrank,reverse=True)[:4]])
print("Additional unbounded primitive projection coverage",dict(partial))
for key,vals in scores.items(): print(key,len(vals),"max",max(vals))
print("Wins or points outside original box",exceptional)
```
