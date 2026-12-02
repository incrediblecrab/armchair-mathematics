```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial, lcm, prod
import sympy as sp

Q = sp.Rational
n, d, alpha = 5, 8, Q(2, 3)
lam, mu, beta = (3, 3, 2), (3, 3, 1, 1), (2, 2, 2, 1, 1)

def parts(s, cap):
    if s == 0:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for tail in parts(s-k, k):
            yield (k,) + tail

def dom(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k])
                                    for k in range(1, max(len(a), len(b))+1))

assert dom(lam, mu)
P = sorted(parts(d, d))
delta = tuple(range(d-1, -1, -1))

def character_column(rho):
    # Multiply the Vandermonde alternant by p_r for each part r.
    # Raising one exponent and re-sorting gives its sign in (2.6).
    terms = {delta: 1}
    for r in rho:
        out = defaultdict(int)
        for t, c in terms.items():
            for j in range(d):
                h = t[j] + r
                if h in t[:j]:
                    continue
                u = t[:j] + (h,) + t[j+1:]
                sign = (-1)**sum(v < h for v in t[:j])
                out[tuple(sorted(u, reverse=True))] += sign*c
        terms = out
    return sp.Matrix([terms.get(tuple(x+y for x, y in zip(delta, a+(0,)*d)), 0)
                      for a in P])

def z(rho):
    return prod(k**m * factorial(m) for k, m in Counter(rho).items())

X = sp.Matrix.hstack(*(character_column(r) for r in P))
I = sp.eye(len(P))
assert X * sp.diag(*(Q(1, z(r)) for r in P)) * X.T == I
G = X * sp.diag(*(alpha**len(r)/z(r) for r in P)) * X.T

rows, projections = [], []
for i in range(len(P)):
    v = I.row(i)
    for u, Gu, norm in projections:
        v -= (Gu[i]/norm)*u
    Gu = G*v.T
    rows.append(v)
    projections.append((v, Gu, (v*Gu)[0]))
J = sp.Matrix.vstack(*rows)
assert (J*G*J.T).is_diagonal()
assert all(J[i,i] == 1 and all(not J[i,j] or dom(a, b) for j,b in enumerate(P))
           for i,a in enumerate(P))

def dim(a):
    if len(a) > n:
        return sp.Integer(0)
    t = a + (0,)*(n-len(a))
    return prod(Q(t[i]-t[j]+j-i, j-i) for i,j in combinations(range(n), 2))

def normalized_jack(a):
    row = J.row(P.index(a))
    coeff = [c*dim(b) for c,b in zip(row, P)]
    ev = sum(coeff)
    hook_eval = prod((n-i+alpha*j)/(1+alpha*(w-j-1)+sum(v>j for v in a[i+1:]))
                     for i,w in enumerate(a) for j in range(w))
    assert ev == hook_eval
    print("P(1_5)", a, ev)
    return sp.Matrix(coeff)/ev

D = normalized_jack(lam) - normalized_jack(mu)
den = lcm(*(int(c.q) for c in D))
print("D denominator", den, "numerators", [(a, den*c) for a,c in zip(P,D) if c])
assert sum(D) == 0
print("L(D)", sum(c for a,c in zip(P,D) if a != beta))

L = lambda a: int(a != beta)
shapes = [a for a in P if len(a) <= n]
assert all(dom(a, beta) for a in shapes)
assert all(L(a) >= L(b) for a in shapes for b in shapes if dom(a,b))

def column_product_L(k, a):
    # Multiply the numerator alternant by e_k by incrementing k rows.
    t = a + (0,)*(n-len(a))
    weights = {}
    for indices in combinations(range(n), k):
        b = tuple(x + int(i in indices) for i,x in enumerate(t))
        if all(x >= y for x,y in zip(b,b[1:])):
            b = tuple(x for x in b if x)
            weights[b] = dim(b)/(comb(n,k)*dim(a))
    assert sum(weights.values()) == 1
    return sum(w*L(b) for b,w in weights.items())

for k in range(1,n+1):
    chain = sorted((a for a in parts(d-k,2) if len(a)<=n), reverse=True)
    assert all(dom(a,b) for a,b in zip(chain,chain[1:]))
    vals = [column_product_L(k,a) for a in chain]
    gaps = [x-y for x,y in zip(vals,vals[1:])]
    print("k", k, "chain", chain, "adjacent L-values", gaps)
    assert all(v >= 0 for v in gaps)
```
