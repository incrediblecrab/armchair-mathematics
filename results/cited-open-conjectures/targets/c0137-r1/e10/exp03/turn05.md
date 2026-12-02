```python
from collections import Counter
from functools import lru_cache
from math import gcd
import numpy as np
import sympy as sp

x = sp.Symbol("x")
def phi(d):
    return sp.Poly(sp.cyclotomic_poly(d, x), x, domain=sp.ZZ)

U, V = phi(33), phi(35)
I, J, W = zip(*[(i, j, int(a*b)) for (i,), a in U.terms()
                for (j,), b in V.terms()])
I, J, W = (np.array(t, dtype=np.int64) for t in (I, J, W))

@lru_cache(None)
def mobdiv(d):
    return [(s, int(sp.mobius(d//s))) for s in sp.divisors(d)
            if sp.mobius(d//s)]

def primitive_norm(d, folded_square):
    # Sum of |P(z)|^2 over primitive d-th roots, by Mobius inversion.
    ans = sum(mu*s*folded_square(s) for s,mu in mobdiv(d))
    assert ans >= 0
    return ans

def numerator_zero(d,r):
    degrees = np.concatenate((r*I+J, I+(r+2)*J))
    weights = np.tile(W,2)
    assert int(np.abs(weights).sum())**2 < 2**63
    def square(s):
        a = np.zeros(s,dtype=np.int64)
        np.add.at(a,degrees%s,weights)
        return int(a@a)
    return primitive_norm(d,square) == 0

def at_power(f,r):
    return sp.Poly.from_dict({(i*r,): a for (i,),a in f.terms()}, x,
                             domain=sp.ZZ) if r else sp.Poly(f.eval(1),x,domain=sp.ZZ)

# For an actual twin specialization, d | 4(p+11). Set t=z^(p+11),
# so t^4=1. A primitive d-th root z of S annihilates
# X^220 [U(t X^-11)V(X) + V(t X^-9)U(X)] at X=z.
# Its constant coefficient is t^20=1, its degree <=244, and its
# coefficients are in Q(i). Thus phi(d)<=488; phi(d)^2 >= d/2.
bound = 2*488**2
hits, exceptional = {}, {}
norders = nclasses = 0
for d,ph in enumerate(sp.sieve.totientrange(1,bound+1),1):
    if ph > 488:
        continue
    norders += 1
    h = gcd(4,d)
    for j in range(h):
        r = (-11+j*(d//h))%d
        # Both p and q are coprime to d: p|4(p+11) forces p|44,
        # and q|4(q+9) forces q|36, impossible for p>=41.
        if gcd(r*(r+2),d) != 1:
            continue
        nclasses += 1
        if not numerator_zero(d,r):
            continue
        if d not in (33,35):
            hits.setdefault(d,[]).append(r)
            continue
        assert d == 35
        # At a root of V the value V(z^q)/V(z) is the derivative ratio.
        # After clearing nonzero denominators the test becomes A+q B=0.
        A = (at_power(U,r)*V.diff()).rem(V)
        B = (sp.Poly(x**((r+1)%d),x)*at_power(V.diff(),(r+2)%d)*U).rem(V)
        i = next(i for i in range(V.degree()) if B.nth(i))
        q0 = -A.nth(i)/B.nth(i)
        inconsistent = next((j for j in range(V.degree())
                             if A.nth(j)*B.nth(i) != A.nth(i)*B.nth(j)),None)
        if inconsistent is not None:
            j = inconsistent
            print("denominator exception",d,"p mod d",r,
                  "(i,A_i,B_i),(j,A_j,B_j)",(i,A.nth(i),B.nth(i)),
                  (j,A.nth(j),B.nth(j)),flush=True)
        elif q0.is_Integer and q0 >= 43 and (int(q0)-2)%d == r:
            if sp.isprime(q0) and sp.isprime(q0-2):
                exceptional.setdefault(int(q0)-2,[]).append(d)
        else:
            print("denominator exception",d,"forces inadmissible q",q0,flush=True)
print("complete twin cyclotomic scan:",norders,"orders,",nclasses,
      "admissible (order,residue) tests; order -> p residues",
      hits,"isolated p -> orders",exceptional,flush=True)

def actual_phi(n):
    N = int(sp.totient(n))
    a = [1]+[0]*N
    for s,mu in mobdiv(n):
        if mu == 1:
            for j in range(N,s-1,-1):
                a[j] -= a[j-s]
        else:
            for j in range(s,N+1):
                a[j] += a[j-s]
    return a

def actual_orders(p):
    A,B = actual_phi(33*p),actual_phi(35*(p+2))
    gap = abs(len(A)-len(B))
    assert gap == 4*p+44
    S = np.zeros(max(len(A),len(B)),np.int64)
    S[:len(A)] += A
    S[:len(B)] += B
    assert sum(abs(int(c)) for c in S)**2 < 2**63
    @lru_cache(None)
    def square(s):
        a = np.pad(S,(0,(-len(S))%s)).reshape(-1,s).sum(axis=0)
        return int(a@a)
    return tuple(d for d in sp.divisors(gap) if primitive_norm(d,square)==0)

types = Counter()
for p in sp.primerange(41,3001):
    if sp.isprime(p+2):
        got = actual_orders(p)
        predicted = tuple(sorted([d for d,rs in hits.items() if p%d in rs] +
                                 exceptional.get(p,[])))
        assert got == predicted,(p,got,predicted)
        types[got] += 1
print("independent actual S checks for all twins 41<=p<=3000:",
      sum(types.values()),"order sets and counts",dict(types),flush=True)
```
