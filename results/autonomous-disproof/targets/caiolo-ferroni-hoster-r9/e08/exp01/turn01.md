```python
from math import comb
from functools import cache
from fractions import Fraction
import sympy as sp

t = sp.Symbol("t")

# Bottom row of Q^{-1}, and H*=Q^{-1}Z. Lists are in ascending degree.
def add_interval(out, a, d, multiplicity, for_H=False):
    # -Q_d, or Z_d-Q_d when forming H* at the top
    c = (-1)**(d+1) * multiplicity
    if not c:
        return
    for j, v in enumerate(a):
        if v:
            w = c*v
            for i in range(d+1-int(for_H)):
                out[i+j] += w

@cache
def boolean(j):
    if j == 0:
        return [1]
    a = [0]*(j+1)
    for i in range(j):
        add_interval(a, boolean(i), j-i, comb(j,i))
    return a

@cache
def circuit_hyperplane(r):
    a = [0]*r
    for i in range(r-1):
        add_interval(a, boolean(i), r-1-i, comb(r,i))
    return a

def gamma(h):
    n = len(h)-1
    assert h == h[::-1], h
    g = []
    for i in range(n//2+1):
        g.append(h[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

@cache
def delta(r):
    return gamma([r*a-b for a,b in zip(boolean(r-1), circuit_hyperplane(r))])

def fully_relaxed(r, e):
    # e[j] is the elementary symmetric function in the leg sizes,
    # or the coefficient of a single monomial in that function.
    # whole[h] sums the Q^{-1} entries over unions of h full legs.
    whole = {}
    for h in range(1,r-1):
        a = [0]*(h+2)
        for j in range(h+1):
            add_interval(a, boolean(j), h+1-j, comb(r-j,h-j)*e[j])
        for i in range(1,h):
            add_interval(a, whole[i], h-i, comb(r-i,h-i))
        whole[h] = a
    H = [0]*r
    for j in range(r):
        add_interval(H, boolean(j), r-j, e[j], True)
    for h,a in whole.items():
        add_interval(H, a, r-h-1, 1, True)
    return gamma(H)

def endpoint_generators(r):
    # u_i=s_i-2. At b=0 and b=e_{r-1}/r, extract the coefficient
    # of each square-free u-monomial of size m, multiplied by r.
    # b=B-k is the number of unrelaxed balanced transversals.
    out = []
    for m in range(r):
        e = [comb(r-m,j-m)*2**(j-m) if j>=m else 0 for j in range(r)]
        A = [r*c for c in fully_relaxed(r,e)]
        out.extend([tuple(A),tuple(c-e[-1]*v for c,v in zip(A,delta(r)))])
    return out

def simple_between(lo, hi):
    lo, hi = Fraction(lo), Fraction(hi)
    n = lo.numerator//lo.denominator
    if n+1 < hi:
        return Fraction(n+1)
    if lo == n:
        q = 1/(hi-n)
        return n+Fraction(1,1+q.numerator//q.denominator)
    return n + 1/simple_between(1/(hi-n),1/(lo-n))

def at_minus(g, a):
    p,q = a.numerator,a.denominator
    return sum(c*(-p)**i*q**(len(g)-1-i) for i,c in enumerate(g))

def certify(r):
    gens = endpoint_generators(r)
    d = (r-1)//2
    roots = []
    for idx, g in enumerate(gens):
        if min(g)<=0:
            return ("nonpositive generator coefficient", idx, g)
        P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
        iso = P.intervals(eps=sp.Rational(1,10**11))
        if len(iso)!=d or any(m!=1 or h>=0 for (l,h),m in iso):
            return ("generator needs closer analysis",idx,g,iso)
        roots.append([(-h,-l) for (l,h),m in reversed(iso)])
    sep = []
    for j in range(d-1):
        L = max(row[j][1] for row in roots)
        U = min(row[j+1][0] for row in roots)
        if L>=U:
            return ("no common gap certified",j,str(L),str(U))
        sep.append(simple_between(L,U))
    margins = [min(g[0] for g in gens)]
    margins += [min((-1)**i*at_minus(g,a) for g in gens) for i,a in enumerate(sep,1)]
    margins.append(min(g[-1] for g in gens))
    assert min(margins)>0
    return ("PASS", [str(a) for a in sep], margins)

for r in range(7,21):
    print(r,certify(r),flush=True)

r,p,l = 7,3,3
e = [sum(comb(l,i)*p**i*comb(r-l,j-i)*2**(j-i)
         for i in range(max(0,j-r+l),min(j,l)+1)) for j in range(r)]
B = p**(l-1)*2**(r-l)
A,D = fully_relaxed(r,e),delta(r)
G0 = tuple(c-B*v for c,v in zip(A,D))
k = sp.Symbol("k")
P = sum((c+k*v)*t**i for i,(c,v) in enumerate(zip(G0,D)))
disc = sp.Poly(sp.discriminant(P,t),k)
print("example (r,p,full legs,B,G0,Delta) =", (r,p,l,B,G0,D))
print("discriminant, ascending k coefficients:", list(reversed(disc.all_coeffs())))
print("feasible discriminant roots:",disc.intervals(inf=0,sup=B))
print("Sturm negative roots at k=0:",sp.Poly(P.subs(k,0),t).count_roots(-sp.oo,0))
```
