```python
from itertools import product
from math import comb, factorial
from functools import cache
import sympy as sp

def ideal_data(outer, inner):
    # Each sublevel ideal, together with the removed cells, is a strict shape.
    states = [p for p in product(*(range(a, b + 1) for a, b in zip(inner, outer)))
              if all(y == 0 or x > y for x, y in zip(p, p[1:]))]
    assert states[0] == inner and states[-1] == outer
    sub = [[i for i, p in enumerate(states) if all(x <= y for x, y in zip(p, q))]
           for q in states]
    return states, sub

def chains(sub, start, steps):
    rows = [[int(i == start) for i in range(len(sub))]]
    for _ in range(steps):
        old = rows[-1]
        rows.append([sum(old[i] for i in indices) for indices in sub])
    return rows

@cache
def inverse_vandermonde(start, s):
    return sp.Matrix([[x**i for i in range(s + 1)]
                      for x in range(start, start + s + 1)]).inv()

z = sp.Symbol("m")
for (b, c), u, v in product(((3, 2), (4, 2), (4, 3)), (3, 4), (1, 2)):
    inner = (u, v, 0, 0)
    s = 5 - v + b + c
    states, sub = ideal_data((6, 5, b, c), inner)
    sup = [[] for _ in states]
    for j, indices in enumerate(sub):
        for i in indices:
            sup[i].append(j)
    f = chains(sub, 0, s + 1)
    g = chains(sup, len(states) - 1, s + 1)
    marked = [i for i, p in enumerate(states) if p[0] == 6]

    # H(t,m) = (h+s)! Omega_m(t)/(t)_h, h=m+6-u.
    # The top row itself gives the reciprocity roots for every m >= 0.
    # H has t-degree s. At k=1,...,s+1 each summand has m-degree
    # (k-x)+(s+1-k) <= s, so the grid recovers H as a bivariate identity.
    grid = []
    for k in range(1, s + 2):
        cumulative = [0] + [sum(f[x][i] * g[k-x][i] for i in marked)
                            for x in range(1, k + 1)]
        N = [q - p for p, q in zip(cumulative, cumulative[1:])]
        assert sum(N) == f[k][-1] and min(N) >= 0
        row = []
        for m in range(s + 1):
            h = m + 6 - u
            omega = sum(n * comb(m + k - x, k - x) for x, n in enumerate(N, 1))
            row.append(factorial(k-1) * (factorial(h+s) // factorial(h+k-1)) * omega)
        grid.append(row)

    C = inverse_vandermonde(1, s) * sp.Matrix(grid) * inverse_vandermonde(0, s).T
    # Check against unmarked ideal chains of an extended shape off both grids.
    m, k = s + 3, s + 2
    h = m + 6 - u
    _, extended_sub = ideal_data((6 + m, 5, b, c), inner)
    omega = chains(extended_sub, 0, k)[-1][-1]
    value = sum(C[j,i] * k**j * m**i for j in range(s+1) for i in range(s+1))
    assert value * factorial(h+k-1) == omega * factorial(h+s) * factorial(k-1)

    pos = [a for a in C if a > 0]
    neg = [a for a in C if a < 0]
    print((b,c,u,v), "s =", s, "H monomial counts (+,0,-) =",
          (len(pos), (s+1)**2 - len(pos) - len(neg), len(neg)),
          "smallest positive =", min(pos), "H(0,0) =", C[0,0])
    for j in range(s + 1):
        if any(C[j,i] < 0 for i in range(s+1)):
            p = sp.Poly(sum(C[j,i]*z**i for i in range(s+1)), z)
            print("  [t^%d]H =" % j, sp.factor(p.as_expr()),
                  "nonnegative-axis root intervals =", p.intervals(inf=0))
```
