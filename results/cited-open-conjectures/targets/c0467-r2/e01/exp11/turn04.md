```python
from functools import cache
from itertools import permutations, accumulate
from math import comb, factorial, gcd, lcm, prod
from collections import Counter
import sympy as S

# Positive control: (6,6) was the only polynomial case in the 21-pair scan.
# Reconstruct its graded character independently and test actual effectiveness.
T = [(6,), (3,3), (4,2), (5,1), (2,2,2), (3,2,1), (4,1,1),
     (2,2,1,1), (3,1,1,1), (2,1,1,1,1), (1,)*6]
t = S.symbols("t")
def poly(x):
    return S.Poly(x, t, domain=S.ZZ)

def ways(mu, bound):
    v = [1] + [0]*bound
    for j in mu:
        for i in range(j, bound+1):
            v[i] += v[i-j]
    return v

def graded_trace(mu):
    r,L,f = len(mu),lcm(*mu),mu.count(1)
    m = 2*r-1
    top = (m+1)*L-1
    q = ways(mu,6*top)
    N = [q[6*k]**2 for k in range(top+1)]
    if f:
        other = list(mu)
        other.remove(1)
        # One singleton violates precisely when the two remaining sums total <6k.
        cuts = list(accumulate(ways(other*2,6*top)))
        for k in range(1,top+1):
            N[k] -= f*cuts[6*k-1]
    h = [sum((-1)**j*comb(m,j)*N[k-j*L] for j in range(min(m,k//L)+1))
         for k in range(top+1)]
    assert not any(h[m*L:])
    H = S.Poly.from_list(h[:m*L][::-1],t,domain=S.ZZ)
    A = H*prod(poly(1-t**j)**2 for j in mu)
    B = poly(1-t)*poly(1-t**L)**m
    v = A.exquo(B)
    assert v.degree() <= 10
    return [int(v.nth(j)) for j in range(11)]

@cache
def young(mu, lam):
    if not mu:
        return int(not any(lam))
    return sum(young(mu[1:],lam[:i]+(s-mu[0],)+lam[i+1:])
               for i,s in enumerate(lam) if s>=mu[0])

# Jacobi-Trudi expansion of each irreducible into Young permutation characters.
def irr(lam):
    n = len(lam)
    terms = Counter()
    for p in permutations(range(n)):
        shape = [s-i+j for i,(s,j) in enumerate(zip(lam,p))]
        if min(shape) >= 0:
            sgn = (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
            terms[tuple(sorted(filter(None,shape),reverse=True))] += sgn
    return [sum(c*young(mu,nu) for nu,c in terms.items()) for mu in T]

A = S.Matrix([irr(lam) for lam in T])
sizes = S.diag(*[720//prod(i**k*factorial(k) for i,k in Counter(mu).items())
                 for mu in T])
assert A*sizes*A.T == 720*S.eye(11)
V = S.Matrix([graded_trace(mu) for mu in T])
M = A*sizes*V/720
assert all(v.is_Integer and v>=0 for v in M)
vol = V*S.ones(11,1)
Y = S.Matrix([[young(mu,lam) for lam in T] for mu in T])
orbits = Y.inv()*vol
assert all(v.is_Integer and v>=0 for v in orbits)
print("class and stabilizer-block order:",T)
print("(6,6) h*:",list(V[-1,:]))
print("minimum irreducible multiplicity by degree:",[min(M[:,j]) for j in range(11)])
print("number of irreducibles present by degree:",[sum(v!=0 for v in M[:,j]) for j in range(11)])
print("volume traces:",list(vol))
print("Young orbit multiplicities:",list(orbits))
```
