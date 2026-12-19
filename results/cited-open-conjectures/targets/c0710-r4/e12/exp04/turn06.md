```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from collections import Counter, defaultdict
from functools import cache
from sympy import factorint

# Search for source point lists certifiable by a degree-three elliptic
# quotient. Work in u=-x, so the six branch points are the indices.
# Normalize the unique fiber of three odd preimages to be the poles D.
# Each other branch fiber is (u-v)*linear(u)^2, allowing a double
# root at infinity. At the three poles those numerators are proportional.
def sqrtq(q):
    q=F(q)
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

@cache
def sf(n):
    assert n
    return (1 if n>0 else -1)*prod(int(p) for p,e in factorint(abs(n)).items() if e%2)

def eqclass(v):
    return sf(v.numerator*v.denominator)

def linear_candidates(D,s,v):
    a,b,c=D
    r=[sqrtq(F((d-s)*(a-v),(d-v)*(a-s))) for d in D]
    assert all(r)
    ans=set()
    for e,f in product((1,-1),repeat=2):
        weights=[(b-c)*r[0],(c-a)*r[1]*e,(a-b)*r[2]*f]
        A=sum(weights); B=-sum(d*t for d,t in zip(D,weights))
        assert A or B
        if any(A*d+B==0 for d in D): continue
        if A:
            q=B/A
            ans.add((q.denominator,q.numerator))
        else:
            ans.add((0,1))
    return ans

def add(P,Q,R):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        a,b,c=R
        m=((x-a)*(x-b)+(x-a)*(x-c)+(x-b)*(x-c))/(2*y)
    else:
        m=(w-y)/(z-x)
    v=m*m+sum(R)-x-z
    return v,m*(x-v)-y

def tors_possible(P,R):
    if P is None: return 1
    if not P[1]: return 2
    P2=add(P,P,R)
    if P2==(P[0],-P[1]): return 3
    if not P2[1]: return 4
    if not add(P2,P,R)[1]: return 6
    if not add(P2,P2,R)[1]: return 8
    return 0

def elliptic(D,I,A,B):
    s,v,w=I
    N=lambda u:(u-s)*(A*u+B)**2
    den=lambda u:prod(u-d for d in D)
    f=lambda u:F(N(u),den(u))
    roots=[f(i) for i in I]
    assert len(set(roots))==3
    u=-1
    while f(u) in roots: u-=1
    k=eqclass(prod(u-i for i in D+I)*prod(f(u)-e for e in roots))
    er=sorted(k*t for t in roots)
    scale=F(eqclass(er[1]-er[0]),er[1]-er[0])
    er2=[scale*(e-er[0]) for e in er]
    den2=lcm(*(e.denominator for e in er2))
    E=tuple(int(e*den2**2) for e in er2)
    U=den2**2*scale*(k*A*A-er[0])
    y=sqrtq(prod(U-e for e in E))
    assert y is not None
    return E,tors_possible((U,y),E)

def refl(S):
    return tuple(S[-1]-s for s in reversed(S))
def centers(S):
    a,b,e=S[0],S[1],S[-1]
    out={}
    for v in range(1,57):
        for u in range(v-56,57):
            if gcd(u,v)!=1 or u in (0,v): continue
            k=(e-a)*u; m=(b-a)*v
            if k==m: continue
            c=F(m*e-k*b,k-m)
            if -c in S or prod(c.numerator+s*c.denominator for s in S)<0: continue
            if sqrtq(prod(c+s for s in S)) is None: continue
            z=[1/(c+s) for s in S]
            ds=[zj-min(z) for zj in z]
            L=lcm(*(x.denominator for x in ds))
            n=[int(L*x) for x in ds]
            G=gcd(*n); T=tuple(sorted(t//G for t in n))
            if T[-1]<=56: out[c]=T
    return out

nclass=0; models=0; orders=Counter(); eligible=defaultdict(list)
for D in combinations(range(57),3):
    a,b,c=D
    buckets=defaultdict(list)
    for s in range(57):
        if s in D: continue
        key=(sf((b-s)*(a-s)),sf((c-s)*(a-s)))
        buckets[key].append(s)
    groups=(buckets.values() if a==0 else [buckets[(sf(a*b),sf(a*c))]])
    for group in groups:
        for I in combinations(group,3):
            S=tuple(sorted(D+I))
            if S[0] or gcd(*S)!=1 or S>refl(S): continue
            nclass+=1
            s,v,w=I
            ls=linear_candidates(D,s,v)&linear_candidates(D,s,w)
            for A,B in sorted(ls):
                models+=1
                E,o=elliptic(D,I,A,B); orders[o]+=1
                if o:
                    eligible[S].append((D,I,A,B,E,o))
print("three-fiber squareclass matches",nclass,"cubic quotient models",models,
      "orders of old infinity image (0=infinite)",dict(sorted(orders.items())),
      "eligible source shapes",len(eligible))
ne=0; distinct=0
for S,rows in sorted(eligible.items()):
    C=centers(S)
    if not C: continue
    ne+=1
    if any(min(T,refl(T))!=S for T in C.values()): distinct+=1
    if ne<=60:
        print("S",S,"D,I,A,B,E,order",rows,
              "transport centers -> targets",[(str(c),T) for c,T in sorted(C.items())])
print("eligible with compact transport",ne,"with nonself transport",distinct)
```
