```python
from collections import Counter
from itertools import permutations
import numpy as np
import sympy as sp

lam, nu, mu = (5,5,5,5), (11,10,8,6), (15,10,10,10)
def labels(x):
    return tuple(x[i]-x[i+1] for i in range(3)) + (x[3],)
print("Dynkin labels (lambda,nu,mu):", list(map(labels, (lam,nu,mu))))

def pair_roots(n):
    return [tuple(int(k==i)+int(k==j) for k in range(n))
            for i in range(n) for j in range(i,n)]
A = [tuple(int(k==i)-int(k==j) for k in range(4))
     for i in range(4) for j in range(i+1,4)]
roots = A + pair_roots(4)
tworho = tuple(map(sum, zip(*roots)))
assert all(x % 2 == 0 for x in tworho)
rho = tuple(x//2 for x in tworho)
degree_bound = len(roots) - sp.Matrix(roots).rank()
print("rho and BZ dimension bound:", rho, degree_bound)

S = [(p, (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
     for p in permutations(range(4))]

# In Steinberg's formula the first ordinary permutation fixes t*lambda.
# Check its entire signed shift polynomial against the factors to be cancelled.
den = Counter({(0,0,0,0): 1})
for r in A:
    old = list(den.items())
    for q, v in old:
        den[tuple(x+y for x,y in zip(q,r))] -= v
assert {q:v for q,v in den.items() if v} == {
    tuple(rho[i]-rho[p[i]] for i in range(4)): sign for p,sign in S}

def arguments(t):
    L, N = [tuple(t*a+b for a,b in zip(w,rho)) for w in (lam,nu)]
    total = sum(L)+sum(N)-t*sum(mu)-2*sum(rho)
    # A sign flip makes the coordinate sum negative, hence unpartitionable.
    assert total < 2*min(L+N)
    terms = Counter()
    for p, sign in S:
        q = tuple(t*(lam[i]-mu[i])+N[p[i]]-rho[i] for i in range(4))
        if min(q) >= 0:
            terms[tuple(sorted(q))] += sign  # pair_roots(4) is permutation invariant
    return {q:v for q,v in terms.items() if v}

ts = range(1, 2*(int(degree_bound)+1)+1)
args = {t:arguments(t) for t in ts}
qs = set().union(*(set(d) for d in args.values()))
limits = tuple(max(q[i] for q in qs) for i in (1,2,3))

# Exact coefficients of prod_{i<=j}(1-z_i*z_j)^(-1) in three variables.
# Binary geometric factors suffice up to the coordinate bounds.
P = np.zeros(tuple(x+1 for x in limits), dtype=object)
P[0,0,0] = 1
for r in pair_roots(3):
    while all(x<=m for x,m in zip(r,limits)):
        dst = tuple(slice(x,None) for x in r)
        src = tuple(slice(None,-x if x else None) for x in r)
        P[dst] = P[dst] + P[src]
        r = tuple(2*x for x in r)

def four(q):
    d,a,b,c = q
    ans = 0
    # i,j,k count edges from coordinate 0; its loop uses the even remainder.
    for i in range(min(d,a)+1):
        for j in range(min(d-i,b)+1):
            rem = d-i-j
            for k in range(rem%2, min(rem,c)+1, 2):
                ans += P[a-i,b-j,c-k]
    return ans

values = {q:four(q) for q in qs}
mult = {t:sum(v*values[q] for q,v in terms.items()) for t,terms in args.items()}
T = sp.Symbol("t")
for parity in (0,1):
    points = [(t,mult[t]) for t in ts if t%2==parity]
    f = sp.Poly(sp.interpolate(points,T),T)
    print("parity", parity, "exact values", [y for _,y in points],
          "constituent", sp.factor(f.as_expr()), "linear coefficient", f.nth(1))
```
