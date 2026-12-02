```python
from functools import cache
from math import comb, gcd, floor
from fractions import Fraction
from itertools import product
import numpy as np

# All polynomial tuples are gamma coefficients, in ascending order.
def lin(deg, terms):
    out = [0] * (deg // 2 + 1)
    for c, p in terms:
        for i, v in enumerate(p):
            out[i] += c*v
    return tuple(out)

def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

@cache
def S(d):
    # Gamma polynomial of 1+x+...+x^d, with center d/2.
    return tuple((-1)**i * comb(d-i, i) for i in range(d//2+1))

@cache
def boolean(k):
    if k == 0:
        return (1,)
    return lin(k, ((comb(k,a)*(-1)**(k-a+1), mul(S(k-a), boolean(a)))
                   for a in range(k)))

@cache
def full(s, h, j):
    # Bottom-to-top entry of T^{-1} on U(s,h) + j free elements.
    k = s+j
    terms = []
    for a in range(s):
        for b in range(j+1):
            d = k-a-b
            terms.append((comb(h,a)*comb(j,b)*(-1)**(d+1),
                          mul(S(d), boolean(a+b))))
    for b in range(j):
        d = j-b
        terms.append((comb(j,b)*(-1)**(d+1), mul(S(d), full(s,h,b))))
    return lin(k, terms)

@cache
def ordinary_term(r, k):
    d = r-k
    return tuple((-1)**(d+1)*v for v in mul(S(d-1), boolean(k)))

@cache
def uniform(r, n):
    return lin(r-1, ((comb(n,k), ordinary_term(r,k)) for k in range(r)))

@cache
def correction_slice(r, s, h, j):
    # Add the flat H union J; remove ordinary flats I union J with |I|>=s.
    d = r-s-j
    return lin(r-1, [((-1)**(d+1), mul(S(d-1), full(s,h,j)))] +
               [(-comb(h,i), ordinary_term(r,i+j))
                for i in range(s, min(h,r-j-1)+1)])

@cache
def correction(r, n, s, h):
    return lin(r-1, ((comb(n-h,j), correction_slice(r,s,h,j))
                     for j in range(min(n-h,r-s-1)+1)))

assert uniform(3,4) == (3,5)
assert uniform(6,6) == (1,52,136)

def primitive(p):
    g = gcd(*p)
    return tuple(c//g for c in p) if g else ()

def negrem(a, b):
    a = list(a)
    while len(a) >= len(b):
        shift = len(a)-len(b)
        u, v = abs(b[-1]), a[-1]*(1 if b[-1]>0 else -1)
        g = gcd(u,v)
        u, v = u//g, v//g
        a = [u*c for c in a]
        for j,c in enumerate(b):
            a[shift+j] -= v*c
        while a and a[-1] == 0:
            a.pop()
        if a:
            a = list(primitive(a))
    return tuple(-c for c in a)

def variations(signs):
    s = [a>0 for a in signs if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(p):
    a = primitive(p)
    b = primitive(tuple(i*p[i] for i in range(1,len(p))))
    seq = [a]
    while b:
        seq.append(b)
        a,b = b,negrem(a,b)
    return (variations([(-1)**(len(f)-1)*f[-1] for f in seq]),
            variations([f[0] for f in seq]), len(seq[-1])-1)

def ev(p, x):
    a,b = x.numerator,x.denominator
    y,z = p[-1],1
    for c in reversed(p[:-1]):
        z *= b
        y = y*a+c*z
    return y

def rational_between(lo, hi):
    if not lo < hi:
        return None
    for den in range(1,1501):
        num = floor(lo*den)+1
        if num < hi*den:
            return Fraction(num,den)
    return Fraction((lo+hi)/2).limit_denominator(10**9)

def separators(polys, roots):
    d = len(polys[0])-1
    cuts = []
    for i in range(d-1):
        lo = max(roots[p][i] for p in polys)
        hi = min(roots[p][i+1] for p in polys)
        t = rational_between(lo,hi)
        if t is None or t >= 0 or any((-1)**(d-i-1)*ev(p,t)<=0 for p in polys):
            return None
        cuts.append(t)
    return cuts

primes = (7,13,31,101)
def lengths(q,s):
    return sorted({s+1,(q+s+1)//2,q}) if q>s else []

def cases(r):
    # G: two disjoint evaluation-graph pools, independent prime fields and lengths.
    for s in range((r+1)//2,r-1):
        for t in range(s+1,r):
            for q,p in product(primes,repeat=2):
                for h,k in product(lengths(q,s),lengths(p,t)):
                    yield ('G',q,p), h*q+k*p,s,h,q**(2*s-r+1),t,k,p**(2*t-r+1)
    # L: one huge low-rank block (or several disjoint copies) plus a graph pool.
    for t in range((r+1)//2,r):
        for s in range(max(1,r-t),t):
            for p in primes:
                for k in lengths(p,t):
                    pool = p*k
                    for m in ((1,3,8) if 2*s>=r else (1,)):
                        for h in sorted({s+1,max(s+1,pool//4),pool,16*pool}):
                            yield ('L',m,p),m*h+pool,s,h,m,t,k,p**(2*t-r+1)

for r in range(6,13):
    boxes, example = [], {}
    for typ,n,s,h,m,t,k,b in cases(r):
        u,v,w = uniform(r,n),correction(r,n,s,h),correction(r,n,t,k)
        corners = []
        for i,j in product((0,m),(0,b)):
            g = tuple(a+i*d+j*e for a,d,e in zip(u,v,w))
            corners.append(g)
            example.setdefault(g,(typ,n,s,h,i,t,k,j))
        boxes.append((tuple(corners),m,b))
    polys = list(example)
    roots = {}
    counts = set()
    for g in polys:
        assert all(c>0 for c in g), (r,example[g],g)
        if r==6:
            A,B,C = g
            D = B*B-4*A*C
            if D<=0:
                print("NONPOSITIVE DISCRIMINANT",r,example[g],g,D,flush=True)
                if D<0:
                    raise SystemExit
        else:
            vm,v0,gcddeg = sturm(g)
            counts.add((vm,v0,gcddeg))
            if vm-v0 != len(g)-1:
                import sympy as sp
                x=sp.Symbol('x')
                P=sp.Poly.from_list(list(reversed(g)),gens=x)
                neg=sum(mult*f.count_roots(-sp.oo,0) for f,mult in P.sqf_list()[1])
                print("EXCEPTION",r,example[g],g,"negative roots with multiplicity",neg,flush=True)
                if neg < len(g)-1:
                    raise SystemExit
        # Numerical roots only propose rational cuts; every sign test below is exact.
        rr = np.roots([c/g[-1] for c in reversed(g)])
        roots[g] = sorted(z.real for z in rr)
    cuts = separators(polys,roots)
    unresolved = []
    covered_pairs = 0
    for corner,m,b in boxes:
        local = cuts if cuts is not None else separators(corner,roots)
        if local is None:
            unresolved.append((example[corner[-1]],m,b))
        else:
            covered_pairs += (m+1)*(b+1)
    print("rank",r,"rectangles",len(boxes),"distinct corner polynomials",len(polys),
          "certified indexed integer pairs",covered_pairs,
          "common cuts",None if cuts is None else list(map(str,cuts)),
          "corner Sturm triples",sorted(counts),"unresolved",len(unresolved),unresolved[:1],flush=True)
    if r==6:
        g=max(polys,key=lambda z: Fraction(4*z[0]*z[2],z[1]**2))
        A,B,C=g
        print("closest rank-6 corner by 4AC/B^2:",example[g],"gamma",g,
              "4AC/B^2",Fraction(4*A*C,B**2),"D",B**2-4*A*C,flush=True)
    if r in (6,12):
        desc=next((case for case in cases(r)
                   if case[0]==('G',31,13) and case[2]==(r+1)//2
                   and case[3]==31 and case[5]==r-1 and case[6]==r),None)
        if desc:
            typ,n,s,h,m,t,k,b=desc
            print("rebuildable rectangle",desc,"uniform",uniform(r,n),
                  "per-block deltas",correction(r,n,s,h),correction(r,n,t,k),flush=True)
```
