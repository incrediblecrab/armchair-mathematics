```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt, lcm, prod
from time import monotonic
from sympy import Poly, symbols, factorint, ZZ

# Refine the cover of the sole induced quintet, not the height bound.
# A rational quadratic factor f of a square condition gives a conic
# y²=A*f(t) on the twist containing t=infinity, where A=lc(f).
# Parametrizing this conic can split previously irreducible quartics.
# Test all resulting degree-four products on the constant-point twist.
T = (0,1,49,51,65)
P = (1,19,29,33,46,53)
shared39 = (0,1,4,19,29,33,38,39,46,52,53,55)
panels = [("induced quintet",T),("six paired indices",P),
          ("two unresolved index-39 lifts",shared39),
          ("8,39 lift",tuple(sorted((*shared39,8)))),
          ("12,39 lift",tuple(sorted((*shared39,12))))]
V = symbols("v")
start = monotonic()

def square(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def fac(n):
    assert n
    return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())

def primitive(coeff):
    den = lcm(*(F(x).denominator for x in coeff))
    a = tuple(int(den*x) for x in coeff)
    g = gcd(*a) * (1 if a[0]>0 else -1)
    return tuple(z//g for z in a)

@lru_cache(None)
def full(J,k):
    a,b,c = J
    h,m = F(b-a,c-b),F(k-c,c-b)
    return primitive((1,4*m,-2*(h+4*m+2*m*h+1),4*m*(h+1),(h+1)**2))

@lru_cache(None)
def splits(J,k):
    a,b,c = J
    h,m = F(b-a,c-b),F(k-c,c-b)
    out = []
    for j,D in enumerate((m*(1+m),(1+m)*(m+h+1),m*(m+h+1)),1):
        if not square(D.numerator) or not square(D.denominator):
            continue
        r = F(isqrt(D.numerator),isqrt(D.denominator))
        fs = []
        for v in (r,-r):
            if j==1:
                B,C = 2*(m+v),-2*v*h-2*m*h-h-1-2*m-2*v
            elif j==2:
                B,C = 2*(m+v),h+1
            else:
                B,C = 2*(m-v),-h-1-2*m+2*v
            fs.append(primitive((1,B,C)))
        out.append((j,tuple(fs)))
    return tuple(out)

def poly(coeff):
    return Poly.from_list(list(coeff),gens=V,domain=ZZ)

@lru_cache(None)
def pulled(f,G):
    A,B,C = f
    # y=A*t+v => t=(A*C-v²)/(A*(2v-B)).
    M,N = poly((-1,0,A*C)),poly((2*A,-A*B))
    W = Poly(0,V,domain=ZZ)
    n = len(G)-1
    for i,c in enumerate(G):
        W += int(c)*M**(n-i)*N**i
    assert W.degree()==2*n
    parts = W.factor_list()[1]
    return tuple(sorted(tuple(map(int,p.all_coeffs())) for p,e in parts if e%2))

@lru_cache(None)
def chart(p):
    M = 256 if p==2 else p**(3 if p<=7 else 2)
    R = {x*x%M for x in range(M)}
    V0 = {x*x%M for x in range(0,M,p)}
    return M,R,[(x,x*x%M) for x in R],[(x,x*x%M) for x in V0]

@lru_cache(120000)
def loc(p,e,c,f):
    M,R,X,Y = chart(p)
    return (e in R or f in R or
            any((e*x2+c*x+f)%M in R for x,x2 in X) or
            any((e+c*x+f*x2)%M in R for x,x2 in Y))

@lru_cache(30000)
def image(c,b):
    D = c*c-4*b
    places = [(p,chart(p)[0]) for p in sorted(
        {2}|{p for v in (b,D) for p,k in fac(v) if p<=101})]
    ds = [1]
    for p,k in fac(b):
        ds += [p*v for v in ds]
    out = []
    for v in ds:
        for e in (v,-v):
            f = b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(loc(p,e%M,c%M,f%M) for p,M in places):
                out.append(e)
                if len(out)==8:
                    return tuple(out)
    return tuple(out)

def minimize(c,b):
    g = 1
    for p,e in fac(b):
        k=e//4
        if c and k:
            v,z=0,abs(c)
            while z%p==0:
                v+=1
                z//=p
            k=min(k,v//2)
        g*=p**k
    return c//g**2,b//g**4

@lru_cache(None)
def rank_test(H):
    a,b,c,d,e=H
    # Twist by lc(H), ensuring the rational point at infinity.
    I=(12*a*e-3*b*d+c*c)*a*a
    J=(72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3)*a**3
    assert 4*I**3 != J*J
    roots=poly((1,0,-27*I,-27*J)).ground_roots()
    if not roots:
        return "no rational 2-torsion",None
    models=set()
    for r in roots:
        assert r.is_Integer
        r=int(r)
        models.add(minimize(3*r,3*r*r-27*I))
    for c0,b0 in sorted(models,key=lambda m:len(fac(m[1]))):
        K=image(c0,b0)
        if len(K)==8:
            continue
        L=image(-2*c0,c0*c0-4*b0)
        if len(K)*len(L)<8:
            return "rank zero",(c0,b0,K,L)
    return "rank not settled",None

@lru_cache(None)
def multiply(fs):
    Q=Poly(1,V,domain=ZZ)
    for f in fs:
        Q*=poly(f)
    return tuple(map(int,Q.all_coeffs()))

for label,S in panels:
    profiles=Counter()
    outcomes=Counter()
    examples=[]
    distinct=set()
    unfinished=False
    nconic=0
    for J in combinations(S,3):
        if monotonic()-start>228:
            unfinished=True
            break
        for k in S:
            if k in J:
                continue
            for j,pair in splits(J,k):
                for sign,f in enumerate(pair):
                    nconic+=1
                    # The other factor of this split is individually
                    # square up to a known class. All other hit conditions
                    # pull back as full quartics (now degree eight).
                    tests=[(k,pair[1-sign])]
                    tests.extend((l,full(J,l)) for l in S if l not in (*J,k))
                    pool={}
                    for l,G in tests:
                        parts=pulled(f,G)
                        profiles[tuple(sorted(len(p)-1 for p in parts))]+=1
                        for q in parts:
                            if len(q)<=5:
                                pool.setdefault(q,set()).add(l)
                    Fs=tuple(sorted(pool))
                    D=Counter(len(q)-1 for q in Fs)
                    selections=[]
                    for q in Fs:
                        if len(q)==5:
                            selections.append((q,))
                    for u,v in combinations(Fs,2):
                        if len(u)+len(v)==6:
                            selections.append((u,v))
                    if D[1]>=2 and D[2]:
                        selections.extend((u,v,w) for u,v in combinations(
                            [q for q in Fs if len(q)==2],2) for w in Fs if len(w)==3)
                    if D[1]>=4:
                        selections.extend(combinations([q for q in Fs if len(q)==2],4))
                    for block in selections:
                        H=multiply(block)
                        if H in distinct:
                            continue
                        distinct.add(H)
                        status,cert=rank_test(H)
                        outcomes[status]+=1
                        if cert and len(examples)<10:
                            examples.append(dict(base=J,k=k,split=j,sign=sign,
                                conic=f,source_hits=[sorted(pool[q]) for q in block],
                                factors=block,H=H,jacobian_descent=cert))
    print(label,"conics",nconic,"pulled factor degrees",dict(profiles),
          "distinct quartic outcomes",dict(outcomes),
          "partial" if unfinished else "complete for these infinity twists",flush=True)
    for entry in examples:
        print("  finite-twist witness",entry,flush=True)
    if unfinished:
        break
print("elapsed",round(monotonic()-start,1),
      "; a finite infinity twist alone is not a complete slope list")
```
