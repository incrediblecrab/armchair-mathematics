```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
import sympy as s

X, Y = s.symbols("X Y")
Z = s.ZZ

@lru_cache(None)
def phi(n):
    return s.Poly(s.cyclotomic_poly(n, X), X, domain=Z)

def kernel(a, b):
    A, B = phi(a).degree(), phi(b).degree()
    u, v = B // gcd(A, B), A // gcd(A, B)
    d = defaultdict(int)
    for (i,), c in phi(a).terms():
        for (j,), e in phi(b).terms():
            d[i+j, 2*u*i] += c*e
            d[i+j, 2*v*j] += c*e
    return s.Poly.from_dict(dict(d), (X, Y), domain=Z)

def xcontent(P):
    rows = defaultdict(dict)
    for (i, j), c in P.terms():
        rows[j][i,] = c
    g = s.Poly(0, X, domain=Z)
    for row in rows.values():
        g = g.gcd(s.Poly.from_dict(row, X, domain=Z))
    return g.primitive()[1]

def fiber(P, t, j=0, k=1):
    d = defaultdict(int)
    for (i, m), c in P.terms():
        d[k*m,] += c*t**(i+j*m)
    return s.Poly.from_dict(dict(d), Y, domain=Z)

hard = [(3,6),(5,10),(8,12),(7,14),(9,18),(15,30),
        (16,20),(16,24),(20,24),(11,22),(13,26)]
splits = []
for a, b in hard:
    P = kernel(a,b)
    g = xcontent(P)
    for t in (2,3,-2,5,-3):
        F = fiber(P,t)
        if g.degree() == 0 and F.degree() == P.degree(Y) and F.is_irreducible:
            print("Base irreducible: (a,b), X-fiber, irreducible Y-degree:",
                  (a,b), t, F.degree(), flush=True)
            break
    else:
        c, ff = P.factor_list()
        assert P == s.Poly(c,X,Y,domain=Z)*s.prod(f**e for f,e in ff)
        print("Base direct Q-factorization:", (a,b), c,
              [(f.degree(X), f.degree(Y), e) for f,e in ff], flush=True)
        if sum(e for f,e in ff) > 1:
            splits.append((a,b))
            print("Exact split:", [(f.as_expr(), e) for f,e in ff], flush=True)

# If H is irreducible and H(X,0) has a simple nonzero root alpha,
# the branch X=X(z) with X(0)=alpha, H(X(z),z)=0 gives ord(z)=1
# and ord(X)=0. Hence W^k-z/X^j is Eisenstein at z on that branch.
# Capelli then certifies H(X,X^j Y^k) irreducible over Q(X), for EVERY
# k >= 1 and j >= 0. No vertical X-factor is introduced: for X != 0
# the substitution is dominant in Y, and H(0,0)=2 rules out X itself.
simple_counts = Counter()
exceptions = []
nonsquarefree = []
for a,b in combinations(range(2,31),2):
    S0 = phi(a)+phi(b)  # exactly H(X,0)
    assert S0.eval(0) == 2
    _, sq = S0.sqf_list()
    simple_deg = sum(f.degree() for f,e in sq if e == 1)
    if simple_deg != S0.degree():
        nonsquarefree.append((a,b,[(f.degree(),e) for f,e in sq]))
    if not simple_deg:
        exceptions.append((a,b))
    else:
        simple_counts["split base" if (a,b) in splits else "irreducible base"] += 1
print("Positive-degree multiplicity-one part of H(X,0):", dict(simple_counts))
print("No simple root:", exceptions, "; non-squarefree slices:", nonsquarefree)
print("Reducible base kernels:", splits, flush=True)

a,b = 5,7
P = kernel(a,b)
S0 = phi(a)+phi(b)
print("Seed H(X,0):", S0.as_expr(), "; gcd with derivative =", S0.gcd(S0.diff()).as_expr())
assert xcontent(P).degree() == 0
for k in (2,3):
    for j in range(k):
        # Record both the literal first parameter and the first with n != m.
        hs = [h for h in range(1,1001) if h%k == j
              and s.isprime(1+6*h) and s.isprime(1+4*h)
              and 5%(1+6*h) and 7%(1+4*h)]
        if not hs:
            print("Seed k,j without an admissible h <= 1000:", k,j)
            continue
        nontrivial = [h for h in hs if 5*(1+6*h) != 7*(1+4*h)]
        # Additional direct check, independent of the branch argument.
        F = fiber(P,2,j,k)
        c, ff = F.factor_list()
        assert F == s.Poly(c,Y,domain=Z)*s.prod(f**e for f,e in ff)
        print("Seed cover k,j; first h, first distinct-index h; X=2 factor degrees:",
              k,j,hs[0],nontrivial[0] if nontrivial else None,
              [(f.degree(),e) for f,e in ff], flush=True)
```
