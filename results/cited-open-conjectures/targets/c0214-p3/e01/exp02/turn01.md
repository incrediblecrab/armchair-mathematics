```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, floor, ceil, prod
import sympy as sp

m = sp.Symbol("m")
M = sp.Poly(m, m, domain=sp.ZZ)
one = M**0

def rising(a, n):
    return prod((M + a + i for i in range(n)), start=one)

def lattice(b, c, u, v, arm):
    cells = [(r, j) for r, (outer, inner) in enumerate(
        zip((6 + arm, 5, b, c), (u, v, 0, 0)), 1)
        for j in range(r + inner, r + outer)]
    pred = [sum(1 << i for i, (q, p) in enumerate(cells)
                if (q == r and p < j) or (p == j and q < r))
            for r, j in cells]
    ideals, index = [0], {0: 0}
    edges = [[] for _ in cells]
    for i, I in enumerate(ideals):
        for a, req in enumerate(pred):
            bit = 1 << a
            if I & bit or req & ~I:
                continue
            J = I | bit
            if J not in index:
                index[J] = len(ideals)
                ideals.append(J)
            edges[a].append((i, index[J]))
    assert ideals[-1] == (1 << len(cells)) - 1
    return cells, ideals, edges

def marked_counts(b, c, u, v, K):
    cells, ideals, _ = lattice(b, c, u, v, 0)
    bit = 1 << cells.index((1, 6))
    marked = [i for i, I in enumerate(ideals) if I & bit]
    sub = [[i for i, I in enumerate(ideals) if not I & ~J] for J in ideals]
    sup = [[j for j, J in enumerate(ideals) if not I & ~J] for I in ideals]
    f = [[int(I == 0) for I in ideals]]
    g = [[int(I == ideals[-1]) for I in ideals]]
    for _ in range(K):
        f.append([sum(f[-1][i] for i in ids) for ids in sub])
        g.append([sum(g[-1][i] for i in ids) for ids in sup])
    N = {}
    for k in range(1, K + 1):
        previous = 0
        for x in range(1, k + 1):
            # The sublevel ideal at x contains (1,6) iff its label is <= x.
            cumulative = sum(f[x][i] * g[k-x][i] for i in marked)
            N[k, x] = cumulative - previous
            previous = cumulative
        assert previous == f[k][-1] and min(N[k, x] for x in range(1, k+1)) >= 0
    return N

def direct_linear(b, c, u, v, arm):
    cells, ideals, edges = lattice(b, c, u, v, arm)
    d = len(cells)
    f = [int(I == 0) for I in ideals]
    result = Fraction(0)
    for k in range(1, d + 1):
        # Each pair I <= J has one path adding J\I in row-major order.
        for group in edges:
            for i, j in group:
                f[j] += f[i]
        result += Fraction((-1)**(k-1) * comb(d, k) * f[-1], k)
    return result

for (b, c), u, v in product(((3, 2), (4, 2), (4, 3)), (3, 4), (1, 2)):
    s = 5 - v + b + c
    K = s + 1
    N = marked_counts(b, c, u, v, K)
    P = 0 * M
    D = rising(6-u, K)
    for k in range(1, K+1):
        A = sum((N[k, x] * (factorial(k-1) // factorial(k-x)) * rising(1, k-x)
                 for x in range(1, k+1)), start=0*M)
        P += (-1)**(k-1) * comb(K, k) * A * rising(6-u+k, K-k)
    assert P.degree() <= s-1

    small = [direct_linear(b, c, u, v, a) for a in range(11)]
    assert all(P.eval(a) == sp.Rational(val) * D.eval(a) for a, val in enumerate(small))

    intervals = P.intervals(eps=sp.Rational(1, 16))
    probes = {11}
    for (lo, hi), mult in intervals:
        for a in range(floor(lo)-1, ceil(hi)+2):
            if a >= 11:
                probes.add(a)
    negative = [a for a, val in enumerate(small) if val < 0]
    negative += [a for a in sorted(probes) if P.eval(a) < 0]
    diffs = []
    row = [int(P.eval(11+i)) for i in range(P.degree()+1)]
    while row:
        diffs.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]

    print((b,c,u,v), "linear =", sp.factor(P.as_expr()/D.as_expr()))
    print("  degree P:", P.degree(), "real-root intervals:", intervals)
    print("  min forward difference at 11:", min(diffs),
          "min linear for 0..10:", min(small), "at", small.index(min(small)))
    if negative:
        a = min(negative)
        print("  COUNTEREXAMPLE: lambda =", (6+a,5,b,c), "mu =", (u,v),
              "m =", a, "[t] =", sp.Rational(P.eval(a), D.eval(a)))
```
