```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, lcm
import numpy as np
import sympy as sp

# A five-hit pattern can admit a symmetric-pair descent even when the
# offsets themselves are not symmetric. Normalize at its central hit c.
# Write L=lcm(|i-c|), v_i=L/(i-c). Whenever two disjoint pairs of v_i
# have the same sum s, their square products are functions of
# (2*L*t+s)^2, where the normalized terms are 1+(i-c)*t.
def square(x):
    return x >= 0 and isqrt(x)**2 == x
def sqrtq(x):
    x=F(x)
    if square(x.numerator) and square(x.denominator):
        return F(isqrt(x.numerator),isqrt(x.denominator))
    return None

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    r=1 if n>0 else -1
    for p,e in fac(n):
        if e%2:r*=p
    return r
@lru_cache(None)
def ds(n):
    a=[1,-1]
    for p,e in fac(n):a += [p*v for v in a]
    return a
@lru_cache(None)
def local(p,m):
    r=np.arange(m,dtype=np.int64)**2 % m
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
def red(a,b):
    for p,e in fac(b):
        while b%p**4==0 and a%(p*p)==0:
            b//=p**4;a//=p*p
    return a,b
@lru_cache(None)
def rankcert(R):
    for h in R:
        u,v=[h-z for z in R if z!=h]
        a,b=red(u+v,u*v)
        I=image(a,b)
        if len(I)>4:continue
        J=image(-2*a,a*a-4*b)
        if len(I)*len(J)<=4:return a,b,I,J
    return None
X=sp.Symbol("X")
@lru_cache(None)
def torsion(R):
    # Mazur with full E[2]: only orders 1,2,3,4,6,8 occur.
    a=-sum(R);b=sum(u*v for u,v in combinations(R,2))
    ans=set(map(F,R))
    order4=set()
    for h in R:
        v,w=[h-i for i in R if i!=h]
        r=sqrtq(v*w)
        if r is None:continue
        for x in (h+r,h-r):
            if sqrtq(sp_prod(x-i for i in R)) is not None:order4.add(x)
    ans.update(order4)
    for x in order4:
        roots=[sqrtq(x-i) for i in R]
        if None in roots:continue
        for u,v,w in product(*[(z,-z) for z in roots]):
            ans.add(x+u*v+v*w+w*u)
    f=3*X**4+4*a*X**3+6*b*X**2-b**2  # one branch root is zero
    for z in sp.polys.polytools.ground_roots(f,X):
        x=F(int(z.p),int(z.q))
        if sqrtq(sp_prod(x-i for i in R)) is None:continue
        ans.add(x)
        for h in R:
            v,w=[h-i for i in R if i!=h]
            ans.add(h+v*w/(x-h))
    assert all(sqrtq(sp_prod(x-i for i in R)) is not None for x in ans)
    return tuple(sorted(ans))
def sp_prod(vals):
    a=1
    for z in vals:a*=z
    return a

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
def quartet(S):
    for T in combinations(S,4):
        h=T[0];g=gcd(*(i-h for i in T[1:]))
        if tuple((i-h)//g for i in T[1:]) in four:return True
    return False
old={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
     (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
def setups(S):
    for c in S:
        L=lcm(*(abs(i-c) for i in S if i!=c))
        v=sorted(L//(i-c) for i in S if i!=c)
        if v[0]+v[3]!=v[1]+v[2]:continue
        s=v[0]+v[3]; e=v[3]-v[0]; f=v[2]-v[1]
        g=gcd(e,f);e//=g;f//=g
        K=sf(sp_prod(v))
        # Z=(2*L*t+s)/g, X=K*Z^2. The two pair products
        # guarantee Y^2=X(X-K*e^2)(X-K*f^2).
        R=tuple(sorted((0,K*e*e,K*f*f)))
        yield c,L,v,s,g,K,R

stats=Counter();complete={};unresolved=[]
for r in combinations(range(1,19),4):
    S=(0,)+r
    if gcd(*r)!=1 or S>tuple(S[-1]-v for v in reversed(S)):continue
    for c,L,v,s,g,K,R in setups(S):
        prior=quartet(S) or S in old
        stats[prior,"ordinary" if not s else "projective","eligible setups"]+=1
        cert=rankcert(R)
        if cert is None:
            if not prior:unresolved.append(S)
            continue
        stats[prior,"ordinary" if not s else "projective","rank zero setups"]+=1
        ts=set()
        for x in torsion(R):
            z=sqrtq(x/K)
            if z is None:continue
            for w in {z,-z}:
                t=(g*w-s)/(2*L)
                if not t or 1-c*t<=0:continue
                t=t/(1-c*t)
                if all(1+i*t>0 and sqrtq(1+i*t) is not None for i in S):ts.add(t)
        if prior:
            assert not ts
        else:
            if S in complete:assert complete[S]==ts
            complete[S]=ts
            print("COMPLETE",S,"center",c,"L",L,"reciprocals",v,"g",g,
                  "K",K,"roots",R,"(a,b,I,J)",cert,"torsion x",list(map(str,torsion(R))),
                  "signed slopes at index 0",list(map(str,sorted(ts))),flush=True)
print("Setup census (previously classified, type, status):",sorted(stats.items()))
print("New primitive reflection classes:",len(complete),"unresolved eligible:",sorted(set(unresolved)-set(complete)))
scores=Counter();best=None
for S,ts in complete.items():
    for t in ts:
        for g in range(1,56//S[-1]+1):
            n,d=(t/g).as_integer_ratio()
            for h in range(57-g*S[-1]):
                a,q=d*d-h*n*d,n*d
                I=tuple(i for i in range(57) if square(a+q*i))
                assert all(h+g*j in I for j in S)
                scores[len(I)]+=1
                row=(len(I),S,str(t),g,h,a,q,I)
                if best is None or row>best:best=row
print("Exact finite signed-slope placements (reflection included by reversing the AP):",sorted(scores.items()),"best",best)
```
