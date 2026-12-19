```python
from fractions import Fraction as Q
from functools import cache
from math import factorial, prod, comb
import sys
sys.set_int_max_str_digits(0)

@cache
def jet(n):
    a, b, c = 1, 0, 0
    for h in range(1, n + 1):
        m = n + 1 - h
        a, b, c = m*a, m*b + h*a, m*c + h*b
    return a, b, c

@cache
def harmonic(n):
    return sum((Q(1, k) for k in range(1, n + 1)), Q(0))

def screen(J):
    r = len(J)
    F = [[jet(i+j) for j in J] for i in range(r)]
    facts = [factorial(j) for j in J]
    X1, X2diag = [], []
    linear = Q(comb(r, 2))
    for u, x in enumerate(J):
        # Lagrange numerator in the basis R_i(z)=(z+1)...(z+i).
        w = [1]
        g = pshift = 1
        for v, y in enumerate(J):
            if u == v:
                continue
            g *= x-y
            pshift *= x+1-y
            w = [a-(i+1+y)*b for i, (a,b) in
                 enumerate(zip([0]+w, w+[0]))]
        p = Q(pshift, g)
        assert p >= 0
        linear += (x+1)*(harmonic(x+1)-1)*p
        # After extracting j! from each column, row u of B_0^{-1}
        # is w/g. The normalized X_q are similar to the original X_q.
        X1.append([Q(sum(w[i]*F[i][v][1] for i in range(r)), g*facts[v])
                   for v in range(r)])
        X2diag.append(Q(sum(w[i]*F[i][u][2] for i in range(r)), g*facts[u]))
        assert all(sum(w[i]*F[i][v][0] for i in range(r)) ==
                   (g*facts[v] if v == u else 0) for v in range(r))

    z1 = sum(X1[i][i] for i in range(r))
    assert z1 == linear
    z2 = sum(X2diag) + sum(X1[i][i]*X1[j][j] - X1[i][j]*X1[j][i]
                            for i in range(r) for j in range(i))
    c0 = prod(facts)*prod(x-y for i,x in enumerate(J) for y in J[:i])
    assert (c0*z1).denominator == (c0*z2).denominator == 1
    diag1 = [Q(F[i][i][1], F[i][i][0]) for i in range(r)]
    diag2 = (sum(Q(F[i][i][2], F[i][i][0]) for i in range(r)) +
             sum(x*y for i,x in enumerate(diag1) for y in diag1[:i]))
    return z1, z2, z2/diag2, c0

print("r family parameter D floor(c2/c0) floor(10^6 R2/R0) floor(10^6 c0*c2/c1^2)")
for d in (3, 5, 7):
    r = 3*d
    cases = [('gap', N, [v + N*(v >= d) + N*N*(v >= 2*d) for v in range(r)])
             for N in (8, 16, 32)]
    cases += [('close', s, [s+v+v//3 for v in range(r)]) for s in (0, r*r)]
    for family, param, J in cases:
        z1, z2, relative, c0 = screen(J)
        D = comb(r, 2) + sum(J)
        print(r, family, param, D, z2//1, (10**6*relative)//1,
              (10**6*z2/z1**2)//1, flush=True)
        if r == 9 and (family, param) in [('gap', 8), ('close', 0)]:
            print("exact:", J, "c1/c0 =", z1, "c2/c0 =", z2, flush=True)
        if z2 < 0:
            print("COUNTEREXAMPLE:", list(range(r)), J, (2,D-2),
                  "coefficient =", int(c0*z2), flush=True)
```
