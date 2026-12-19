```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from time import monotonic
import sympy as sp

# Try the single-split cases, which the double-split descent did not test.
# On a twist where D*P is square, parametrize that conic. The remaining
# irreducible quartic pulls back to an octic. A rational 4+4 splitting
# gives two new elliptic-cover tests; an irreducible octic does not.
x = sp.Symbol("x")
start = monotonic()
priority = [
 (0,3,4,10,13),(0,1,4,10,14),(0,1,2,11,12),(0,1,6,12,13),
 (0,1,2,5,7),(0,1,5,12,13),(0,1,2,12,13),(0,1,4,11,14),
 (0,1,4,12,13),(0,1,5,11,12),(0,1,7,10,12),(0,3,4,10,14),
 (0,3,4,10,15),(0,1,2,11,15),(0,1,4,10,11),(0,1,10,11,14),
 (0,1,11,12,15),(0,2,11,12,15),(0,2,5,12,15),(0,1,2,5,12),
 (0,1,5,11,15),(0,1,3,6,8),(0,1,5,12,16),(0,3,6,13,16),
 (0,2,3,7,11),(0,1,2,5,15),(0,2,3,4,14),(0,1,4,6,11),
 (0,1,2,7,12),(0,2,3,4,12),(0,1,3,6,11),(0,3,7,8,17),
 (0,3,7,11,18),(0,3,7,14,18),(0,1,3,7,11),(0,1,3,12,13)]
def square(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def sf(z):
    r = 1 if z > 0 else -1
    for p,e in sp.factorint(abs(z)).items():
        if e%2: r *= int(p)
    return r

@lru_cache(None)
def divisors(z):
    out = [1,-1]
    for p in sp.factorint(abs(z)):
        out += [int(p)*i for i in out]
    return out

@lru_cache(None)
def quartic(b,c,d):
    f = sp.Poly((b*x*x-c)**2+4*d*x*(x-1)*(c-b*x),x)
    return tuple(map(int,f.all_coeffs()))

def evalf(F,u,v):
    z = F[0]
    t = v
    for c in F[1:]:
        z = z*u + c*t
        t *= v
    return z

def poly(F):
    return sp.Poly.from_list(list(F),x)

@lru_cache(None)
def splits(F):
    C,ff = poly(F).factor_list()
    factors = [p for p,e in ff for t in range(e)]
    ans = set()
    for n in range(1,len(factors)):
        for idx in combinations(range(len(factors)),n):
            p = sp.prod(factors[i] for i in idx)
            if p.degree()!=2: continue
            q = poly(F).exquo(p.mul_ground(C))
            p,q = sorted(tuple(map(int,z.all_coeffs())) for z in (p,q))
            ans.add((int(C),p,q))
    return sorted(ans)

def res(P,Q):
    a,b,c=P;d,e,f=Q
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)

mods=[(2,128),(3,81),(5,25),(7,49)]+[(p,p) for p in (11,13,17,19,23,29,31,37,41,43)]
@lru_cache(None)
def loc(F,D,p,m):
    sq={i*i%m for i in range(m)}
    points=[(i,1) for i in range(m)]+[(1,i) for i in range(0,m,p)]
    return sum(1<<j for j,(u,v) in enumerate(points) if D*evalf(F,u,v)%m in sq)

@lru_cache(None)
def branches(C,P,Q,F):
    ans=[]
    for D in divisors(C*res(P,Q)):
        E=sf(C*D)
        if all(loc(P,D,p,m)&loc(Q,E,p,m)&loc(F,1,p,m) for p,m in mods):
            ans.append((D,E))
    return ans

@lru_cache(None)
def conic(P,D):
    # Write (U,V) = X*M1 + Y*M0, where M0 is a rational point
    # and D*P(M0)=r^2>0. Intersect with the line Z=r*Y+k*X.
    def pts():
        yield 1,0
        yield 0,1
        for h in range(1,81):
            for t in range(1,h+1):
                if gcd(h,t)!=1: continue
                yield h,t
                yield -h,t
                if h!=t:
                    yield t,h
                    yield -t,h
    for u,v in pts():
        c=D*evalf(P,u,v)
        if not c or not square(c):continue
        l,m=(1,0) if v else (0,1)
        a=D*evalf(P,l,m)
        b=D*evalf(P,u+l,v+m)-c-a
        r=isqrt(c)
        X=sp.Poly(-2*r*x+b,x)
        Y=sp.Poly(x*x-a,x)
        U=X.mul_ground(l)+Y.mul_ground(u)
        V=X.mul_ground(m)+Y.mul_ground(v)
        g=gcd(int(U.content()),int(V.content()))
        U=U.exquo_ground(g); V=V.exquo_ground(g)
        assert U.gcd(V).degree()==0
        return U,V
    return None

@lru_cache(None)
def octic(F,P,D):
    cv=conic(P,D)
    if cv is None:return "no conic seed",None
    U,V=cv
    f=sum((U**(4-j)*V**j).mul_ground(c) for j,c in enumerate(F))
    # F is irreducible over Q, so no rational point above infinity is
    # a root. Each irreducible factor upstairs must have degree 4 or 8.
    assert f.degree()==8
    C,ff=f.factor_list()
    deg=tuple(sorted(p.degree() for p,e in ff for _ in range(e)))
    assert deg in ((8,),(4,4)),deg
    if deg==(8,):return "irreducible",None
    out=sorted(tuple(map(int,p.all_coeffs())) for p,e in ff for _ in range(e))
    return "4+4",(int(C),*out)

def can_split(T,d):
    return any(square((d-i)*(d-j)) for i,j in combinations(T,2))

def setups(S):
    for T in combinations(S,3):
        L=[d for d in S if d not in T]
        s=[can_split(T,d) for d in L]
        if sum(s)!=1:continue
        i=L[s.index(True)];j=L[s.index(False)]
        a=T[0];b,c=[v-a for v in T[1:]]
        F=quartic(b,c,j-a)
        for C,P,Q in splits(quartic(b,c,i-a)):
            yield T,i,j,C,P,Q,F

tested=0; hist=Counter(); casehist=Counter()
allgood=[]; some=[]; noparam=[]; examples=[]
for S in priority:
    best=None
    for T,i,j,C,P,Q,F in setups(S):
        outcomes=[]
        for D,E in branches(C,P,Q,F):
            row=[]
            for p,k in ((P,D),(Q,E)):
                status,data=octic(F,p,k)
                hist[status]+=1
                if status=="4+4":
                    row.append((p,k,data))
                    if len(examples)<4:examples.append((S,T,i,j,p,k,data))
            outcomes.append((D,E,row))
        good=sum(bool(r) for d,e,r in outcomes)
        key=(len(outcomes)-good,-good)
        if best is None or key<best[0]:best=key,T,i,j,outcomes
    tested+=1
    if best is None:
        noparam.append(S);continue
    (left,neg),T,i,j,rows=best
    casehist[left,-neg]+=1
    if not left:allgood.append(S)
    if neg:some.append(S)
    print("S",S,"best anchors",T,"extras",i,j,"twists",
          [(d,e,len(r)) for d,e,r in rows],
          "(last entry counts available split-octic choices)",flush=True)
    if monotonic()-start>235:
        print("Time stop");break
print("Priority classes examined:",tested,"without single-split setup:",noparam)
print("Octic outcomes over all setups:",dict(hist))
print("Best (twists without split,twists with split):",sorted(casehist.items()))
print("At least one split branch:",some,"all branches split:",allgood)
print("Split examples (S,T,split extra,irreducible extra,P,D,(content,H4,K4)):",examples)
```
