```python
from itertools import combinations
import sympy as s

x, y = s.symbols("x y")
bases = [n for n in range(3, 66, 2) if not s.isprime(n) and s.mobius(n) != 0]
P = {n: s.Poly(s.cyclotomic_poly(n, y), y, domain=s.ZZ) for n in bases}
pairs = [(a, b) for a, b in combinations(bases, 2) if P[a].degree() != P[b].degree()]
pairs.remove((15, 35))
pairs.insert(0, (15, 35))
print("bases and totients:", [(n, P[n].degree()) for n in bases], flush=True)

# The leading Y-coefficient of K is the smaller-degree cyclotomic in X.
# Its gcd with K(X,0) = Phi_a(X)+Phi_b(X) is 1, so no X-only factor exists.
# At any degree-preserving fiber, every rational kernel factor therefore
# retains its positive Y-degree, which must be a subset sum of fiber degrees.
unresolved = []
for a, b in pairs:
    A, B = P[a], P[b]
    d = max(A.degree(), B.degree())
    possible = set(range(1, d // 2 + 1))
    witnesses = []
    for t in (2, 0, -2, 3, -3, 4):
        F = A.mul_ground(B.eval(t)) + B.mul_ground(A.eval(t))
        assert F.degree() == d
        _, factors = F.factor_list()
        degrees = sorted(g.degree() for g, e in factors for _ in range(e))
        sums = {0}
        for k in degrees:
            sums |= {v + k for v in sums}
        remaining = possible & sums
        if remaining != possible:
            witnesses.append((t, degrees))
        possible = remaining
        if not possible:
            break
    if possible:
        unresolved.append((a, b))
    print((a, b), "fiber witnesses (X, Q-factor degrees):", witnesses,
          "surviving proper degrees:", sorted(possible), flush=True)

splits = []
for a, b in unresolved:
    A, B = P[a].as_expr(), P[b].as_expr()
    K = s.Poly(A.subs(y, x)*B + B.subs(y, x)*A, x, y, domain=s.QQ)
    unit, factors = K.factor_list()
    product = s.Poly(unit, x, y, domain=s.QQ)
    for g, e in factors:
        product *= g**e
    assert product == K
    print((a, b), "direct kernel factorization (bidegree, multiplicity):",
          [(g.degree_list(), e) for g, e in factors], flush=True)
    if sum(e for g, e in factors) > 1:
        splits.append((a, b))

print("kernel count:", len(pairs), "split kernels:", splits, flush=True)
```
