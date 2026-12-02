```python
from collections import Counter
from itertools import product, combinations_with_replacement
from math import factorial, prod
import sympy as sp

n = 5

def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(min(d, cap), 0, -1):
        for tail in partitions(d-k, k):
            yield (k,) + tail

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k])
                                    for k in range(1, n+1))

parts = {d: list(partitions(d, d)) for d in range(1, 6)}
A, B = {}, {}
for d, shapes in parts.items():
    # A[i,j] is the coefficient of one representative monomial x^i in p_j.
    A[d] = sp.zeros(len(shapes))
    for j, rho in enumerate(shapes):
        counts = Counter()
        for assignment in product(range(n), repeat=len(rho)):
            exp = [0]*n
            for k, v in zip(rho, assignment):
                exp[v] += k
            counts[tuple(exp)] += 1
        for i, eta in enumerate(shapes):
            A[d][i,j] = counts[eta + (0,)*(n-len(eta))]
    B[d] = A[d].inv()
    assert all(dominates(a, b) for i,a in enumerate(shapes) for b in shapes[i+1:])

def z(rho):
    return prod(k**m * factorial(m) for k,m in Counter(rho).items())

def normalized_jack(d, i, t):
    # Unknown v is in power-sum coordinates. Enforce monicity/triangularity
    # and orthogonality to every lower monomial, Eqs. (2.8)-(2.10).
    shapes = parts[d]
    t = sp.sympify(t)
    hall = sp.diag(*(z(r)*t**(-len(r)) for r in shapes))
    constraints = A[d][:i+1,:].col_join((B[d].T * hall)[i+1:,:])
    v = constraints.inv(method="DM")[:,i]
    at_ones = sp.cancel(sum(c*n**len(r) for c,r in zip(v,shapes)))
    return v.applyfunc(lambda c: sp.cancel(c/at_ones))

# At parameter 1 these are exactly the normalized Schurs.
S = {d: sp.Matrix.hstack(*(normalized_jack(d,i,1) for i in range(len(shapes))))
     for d,shapes in parts.items()}
to_S = S[5].inv()
dual = sp.Matrix([[4,2,1,1,1,1,0]]) * to_S
lam, mu = (3,2), (3,1,1)
assert dominates(lam, mu)
i, j = (parts[5].index(r) for r in (lam,mu))
t0 = sp.Rational(3,2)
u, v = (normalized_jack(5,k,t0) for k in (i,j))
print("Degree-5 order:", parts[5])
print("L on power sums:", list(dual))
print("D in power sums:", list(u-v))
print("D in normalized Schurs:", list(to_S*(u-v)))
print("Column coefficients:", (to_S*u)[-1], (to_S*v)[-1])
print("L(D):", (dual*(u-v))[0])

def sparse(d, v):
    return {r:c for r,c in zip(parts[d],v) if c}

def multiply(a,b):
    # p_rho * p_eta is the power sum indexed by their concatenation.
    out = Counter()
    for r,c in a.items():
        for s,e in b.items():
            out[tuple(sorted(r+s,reverse=True))] += c*e
    return out

w = dict(zip(parts[5],dual))
for covers_only in (True, False):
    gens = {}
    for d, shapes in parts.items():
        gens[d] = [sparse(d, S[d][:,k]) for k in range(len(shapes))]
        for k,r in enumerate(shapes):
            for h,s in enumerate(shapes):
                if r == s or not dominates(r,s):
                    continue
                if covers_only and any(q not in (r,s) and dominates(r,q) and
                                       dominates(q,s) for q in shapes):
                    continue
                gens[d].append(sparse(d,S[d][:,k]-S[d][:,h]))
    print("Covers only:" if covers_only else "All strict dominance pairs:")
    for pattern in parts[5]:
        groups = list(Counter(pattern).items())
        choices = [combinations_with_replacement(range(len(gens[d])), m)
                   for d,m in groups]
        values = []
        for selections in product(*choices):
            f = {(): 1}
            for (d,_), indices in zip(groups,selections):
                for k in indices:
                    f = multiply(f,gens[d][k])
            values.append(sum(w[r]*c for r,c in f.items()))
        print(pattern, len(values), min(values))

t = sp.symbols("t", positive=True)
ut, vt = (normalized_jack(5,k,t) for k in (i,j))
print("Symbolic L(D(t)):", sp.factor((dual*(ut-vt))[0]))
```
