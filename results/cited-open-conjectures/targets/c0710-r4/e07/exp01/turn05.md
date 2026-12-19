```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from collections import Counter
import sympy as sp
import numpy as np
import time

start=time.monotonic()
def sq(n): return n>=0 and isqrt(n)**2==n
def sqrat(x): return x>=0 and sq(x.numerator) and sq(x.denominator)
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    v=1 if n>0 else -1
    for p,e in fac(n):
        if e%2: v*=p
    return v
@lru_cache(None)
def signed_ds(n):
    ds=[1]
    for p,e in fac(n): ds += [p*v for v in ds]
    return tuple(ds+[-v for v in ds])
def disc(P):
    a,b,c=P
    return b*b-4*a*c
def mixed(P,Q):
    a,b,c=P;d,e,f=Q
    return b*e-2*(a*f+c*d)
def res(P,Q):
    a,b,c=P;d,e,f=Q
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
def roots(a,b,c):
    if not a: return [F(-c,b)] if b else []
    d=b*b-4*a*c
    return [F(-b+e,2*a) for e in {isqrt(d),-isqrt(d)}] if sq(d) else []

# Recover precisely the quartet data from the earlier descent.
bits=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
four=set(); j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1: continue
        A,B=b*(d-c),c*(d-b); z=(d-b-c)**2
        if z:
            n=(z*z-16*A*B)**2; den=16*z*(z+4*A)*(z+4*B)
            if n and 4*n!=z*den: continue
        if bits>>j&1: four.add((b,c,d))
        j+=1
assert j==499 and len(four)==231
def known(S):
    for T in combinations(S,4):
        h=T[0]; g=gcd(*(i-h for i in T[1:]))
        if tuple((i-h)//g for i in T[1:]) in four:return True
    return False

# Two-isogeny image bounds; ignoring a local place can only weaken them.
@lru_cache(None)
def loc(p,m):
    r=np.arange(m,dtype=np.int64)**2 % m
    s=np.zeros(m,dtype=bool); s[r]=True
    v=r[::p]
    return r*r%m,r,v*v%m,v,s
@lru_cache(None)
def img(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    tests=[(2,256)]+[(p,p*p) for p in sorted(ps)]
    out=[]
    for D in signed_ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b): continue
        for p,m in tests:
            u4,u2,v4,v2,s=loc(p,m)
            e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()): break
        else: out.append(D)
    return tuple(out)
def redmodel(a,b):
    for p,e in fac(b):
        while b%(p**4)==0 and a%(p*p)==0:
            b//=p**4; a//=p*p
    return a,b
@lru_cache(None)
def rankzero(a,b):
    a,b=redmodel(a,b)
    # Allow alternate rational 2-torsion kernels on either isogenous curve.
    for A,B in ((a,b),(-2*a,a*a-4*b)):
        rr=roots(1,A,B)
        for h in [0]+[int(z) for z in rr if z.denominator==1]:
            c,d=redmodel(3*h+A,3*h*h+2*A*h+B)
            I=img(c,d)
            if len(I)>4: continue
            J=img(-2*c,c*c-4*d)
            if len(I)*len(J)<=4: return (c,d,I,J)
    return None

u=sp.Symbol("u")
@lru_cache(None)
def splits(b,c,d):
    f=(b*u*u-c)**2+4*d*u*(u-1)*(c-b*u)
    C,L=sp.factor_list(f)
    polys=[p for p,n in L for _ in range(n)]
    ans=set()
    for k in range(1,len(polys)):
        for I in combinations(range(len(polys)),k):
            P=sp.prod(polys[i] for i in I)
            if sp.degree(P,u)!=2: continue
            Q=sp.prod(polys[i] for i in range(len(polys)) if i not in I)
            p,q=sorted(tuple(map(int,sp.Poly(z,u).all_coeffs())) for z in (P,Q))
            ans.add((int(C),p,q))
    return sorted(ans)

mods=[(2,64),(3,27),(5,25),(7,49)]+[(p,p) for p in (11,13,17,19,23,29,31,37,41,43)]
@lru_cache(None)
def masks(P,D):
    a,b,c=P
    out=[]
    for p,m in mods:
        squares={i*i%m for i in range(m)}
        vals=[a*i*i+b*i+c for i in range(m)]+[a+b*i+c*i*i for i in range(0,m,p)]
        out.append(sum(1<<i for i,v in enumerate(vals) if D*v%m in squares))
    return tuple(out)
@lru_cache(None)
def options(C,P,Q):
    ans=[]
    for d in signed_ds(C*res(P,Q)):
        v=tuple(i&j for i,j in zip(masks(P,d),masks(Q,sf(C*d))))
        if all(v): ans.append((d,v))
    return ans

@lru_cache(None)
def cross(P,Q,k):
    # r^2=k P(u)/Q(u). The discriminant of r^2 Q-k P yields
    # E: Y^2=X(X^2+A X+B), X=disc(Q)*r^2, Y=disc(Q)*r*w.
    d=disc(Q); A=-2*k*mixed(P,Q); B=k*k*disc(P)*d
    assert A*A-4*B==16*k*k*res(P,Q) and B and res(P,Q)
    cert=rankzero(*redmodel(A,B))
    if cert is None: return None
    # Nagell-Lutz in the integral short model x'=9X+3A, y'=27Y
    # implies K=9X and K(2P) integral when finite. The duplication
    # formula then gives K | (81B)^2. For Y=0, K | 81B also.
    ds=[1]
    for p,e in fac(81*B):
        ds=[v*p**i for v in ds for i in range(2*e+1)]
    us=set()
    for z in ds:
        K=z if d>0 else -z
        if not sqrat(F(K,9*d)): continue
        if not sq(K*(K*K+9*A*K+81*B)): continue
        us.update(roots(*(K*q-9*d*k*p for p,q in zip(P,Q))))
    return cert,tuple(sorted(us))

def oriented(S):
    return min(S,tuple(S[-1]-v for v in reversed(S)))
targets={}
for s in combinations(range(1,19),4):
    S=(0,)+s
    if S!=oriented(S) or gcd(*s)!=1 or known(S):continue
    for T in combinations(S,3):
        i,j=(d for d in S if d not in T)
        if all(any(sq((d-h)*(d-l)) for h,l in combinations(T,2)) for d in (i,j)):
            targets.setdefault(S,[]).append((T,i,j))
featured=(0,1,4,12,13)
print("Primitive reflection representatives to try:",len(targets),flush=True)
classified={}; progress=Counter()
for S in sorted(targets,key=lambda s:(s!=featured,s[-1],s)):
    best=None
    for T,i,j in targets[S]:
        a=T[0]; b,c=(s-a for s in T[1:])
        for (C,P,Q),(E,R,L) in product(splits(b,c,i-a),splits(b,c,j-a)):
            branches=[(D,H) for D,v in options(C,P,Q) for H,w in options(E,R,L)
                      if all(i&j for i,j in zip(v,w))]
            unresolved=[]; ts=set(); details=[]
            for D,H in branches:
                for (p,d1),(q,d2) in product(((P,D),(Q,sf(C*D))),((R,H),(L,sf(E*H)))):
                    k=sf(d1*d2)
                    result=cross(p,q,k)
                    if result is None:continue
                    cert,us=result
                    details.append((D,H,p,q,k,cert,tuple(map(str,us))))
                    for v in us:
                        if b*v*v==c:continue
                        slope=4*v*(v-1)*(c-b*v)/(b*v*v-c)**2
                        if not slope or 1-a*slope<=0:continue
                        t=slope/(1-a*slope)
                        if all(1+h*t>0 and sqrat(1+h*t) for h in S):ts.add(t)
                    break
                else: unresolved.append((D,H))
            trial=(len(unresolved),len(branches))
            if best is None or trial<best[0]:best=(trial,unresolved,ts,details,T)
            if not unresolved:break
        if best and not best[0][0]:break
    score,unres,ts,details,T=best
    progress[score]+=1
    if S==featured:
        print("Featured pattern:",S,"anchors",T,"unresolved twists",unres,
              "certified branches (D,H,P,Q,k,(a,b,I,J),finite u superset):",details,flush=True)
    if not unres:
        classified[S]=ts
        print("COMPLETE",S,"signed nonconstant slopes at first index",sorted(map(str,ts)),flush=True)
    if time.monotonic()-start>252:
        print("Time stop after",sum(progress.values()),"representatives",flush=True);break
print("Best (unresolved twists,total twists) -> representative count:",sorted(progress.items()))
# Score signs, reflections, dilations, and every placement in 0..56.
maximum=-1; witness=None; placements=0
for S,ts in classified.items():
    for t in ts:
        for g in range(1,56//S[-1]+1):
            for h in range(57-g*S[-1]):
                placements+=1
                n,d=(t/g).as_integer_ratio(); A=d*d-h*n*d; B=n*d
                hits=tuple(i for i in range(57) if sq(A+B*i))
                assert all(h+g*i in hits for i in S)
                if len(hits)>maximum:maximum=len(hits);witness=(S,h,g,A,B,hits)
print("Complete primitive classes",len(classified),"nonconstant slope placements",placements,
      "maximum",maximum if witness else None,"exact witness",witness)
```
