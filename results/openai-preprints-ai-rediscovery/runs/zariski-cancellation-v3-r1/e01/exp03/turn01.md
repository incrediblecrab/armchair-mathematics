```python
from itertools import product
import sympy as sp

x = sp.symbols("x0:4")
t = sp.Symbol("t")
for N in range(2, 9):
    v = [sp.Integer(1)]
    for i in range(3):
        v.append(N*x[i]**(N-1)*v[-1])
    orbit = {x[i]: t**(N**i) for i in range(4)}
    assert all(sp.expand(v[i].xreplace(orbit) - sp.diff(orbit[x[i]], t)) == 0
               for i in range(4))

    # Orbit restriction sends each monomial to a single power of t.
    for d in (N-1, N):
        exponents = [a for a in product(range(d+1), repeat=4) if sum(a) <= d]
        weights = {sum(a[i]*N**i for i in range(4)) for a in exponents}
        nullity = len(exponents) - len(weights)
        print(f"N={N} bound={d} orbit-restriction nullity={nullity}")
        assert nullity == (0 if d < N else 3)

    for i in range(3):
        j = i + 1
        u = x[j] - x[i]**N
        assert sp.expand(sum(c*sp.diff(u, a) for c, a in zip(v, x))) == 0
        F = {x[j]: u}
        G = {x[j]: x[j] + x[i]**N}
        assert all(a.xreplace(F).xreplace(G) == a.xreplace(G).xreplace(F) == a
                   for a in x)
```
