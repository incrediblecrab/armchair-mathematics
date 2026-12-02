```python
from functools import cache
from fractions import Fraction
from math import gcd, prod
from sympy import primerange

@cache
def gb(q, n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n-k)
    return prod(q**(n-j)-1 for j in range(k)) // prod(q**(j+1)-1 for j in range(k))

@cache
def flag_weights(r):
    # Theorem 4.9, with flag h expanded by inclusion-exclusion into flag f.
    full = (1 << (r-1))-1
    w = [[0]*(full+1) for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        T = full ^ S
        U = T
        while True:
            w[S.bit_count()][U] += (-1)**((T ^ U).bit_count())
            if U == 0:
                break
            U = (U-1) & T
    return w

def gamma_matrix(q, n, r):
    # Column i multiplies N_i; column 0 is the empty flag, N_0 := 1.
    w = flag_weights(r)
    A = [[0]*r for _ in w]
    for U in range(1 << (r-1)):
        ranks = [j for j in range(1, r) if U & (1 << (j-1))]
        i = ranks[0] if ranks else 0
        extensions = prod(gb(q, n-a, b-a) for a,b in zip(ranks, ranks[1:]))
        for row, weights in zip(A, w):
            row[i] += weights[U]*extensions
    return A

def gamma(A, N):
    return tuple(sum(a*b for a,b in zip(row,N)) for row in A)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def primitive(g):
    v = gcd(*g)
    return tuple(a//v for a in g)

grid = [Fraction(a,b) for a,b in [(1,10),(1,6),(1,5),(1,4),(2,7),(3,10),
         (1,3),(7,20),(3,8),(2,5),(3,7),(4,9),(1,2),(5,9),(3,5),(2,3),
         (3,4),(4,5),(1,1),(5,4),(3,2),(2,1),(5,2),(3,1),(4,1)]]
stats = {}
def test(family, r, q, pars, g):
    D = disc(g)
    if min(g) <= 0 or D <= 0:
        print("EXCEPTION", family, r, q, pars, "gamma", g, "discriminant", D, flush=True)
        if D < 0 and min(g) > 0:
            raise SystemExit
    key = family,r
    if key not in stats:
        stats[key] = [0,None,None,set(grid),set(grid)]
    s = stats[key]
    s[0] += 1
    den = g[1]**2 if len(g)==3 else (g[1]*g[2])**2
    if s[1] is None or D*s[1][1] < s[1][0]*den:
        s[1],s[2] = (D,den),(q,pars,primitive(g))
    for v in s[3] | s[4]:
        p, b = -q*v.numerator, v.denominator
        val = sum(a*p**i*b**(len(g)-1-i) for i,a in enumerate(g))
        if val >= 0: s[3].discard(v)
        if val <= 0: s[4].discard(v)

qs = sorted(set([p**k for p in primerange(2,98) for k in range(1,7) if p**k <= 97]
                + [101,257,1009,65537]))
for q in qs:
    for r in (6,7):
        A = gamma_matrix(q,r,r)
        ts = range(2,q+2) if q <= 1009 else sorted({2,3,4,5,8,16,64,256,q//4,q//2,q-1,q,q+1})
        for t in ts:
            h = q+1-t
            N = [1]+[gb(q,r,i)-h*gb(q,r-1,i)+(h-1)*gb(q,r-2,i)
                     for i in range(1,r)]
            g = gamma(A,N)
            test("directions",r,q,t,g)
            if q==2 and t==2:
                print("direction sample",r,q,t,"gamma",g,"primitive discriminant",disc(primitive(g)))
    for n in [*range(7,31),40,64]:
        A = gamma_matrix(q,n,7)
        for s in range(n):
            N = [1]+[gb(q,n,i)-gb(q,s,i) for i in range(1,7)]
            g = gamma(A,N)
            test("deleted",7,q,(n,s),g)
            if (q,n,s)==(2,8,7):
                print("truncation sample",q,n,s,"gamma",g,"primitive discriminant",disc(primitive(g)))

for k,(count,ratio,witness,negative,positive) in stats.items():
    q,pars,g = witness
    print(k,"cases",count,"minimum normalized discriminant at",(q,pars),
          "normalized value",float(Fraction(*ratio)))
    print("common strict signs at z=-q*v; negative v:",*sorted(negative),
          "; positive v:",*sorted(positive))
```
