```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
import sympy as sp

p = 2**61 - 1
q, t = sp.symbols("q t")

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for tail in partitions(n-j, j):
            yield (j,) + tail

@cache
def chi(shape, cycles):
    if not cycles:
        return int(not shape)
    l = len(shape)
    beta = tuple(s + l-1-i for i, s in enumerate(shape))
    ans = 0
    for i, x in enumerate(beta):
        y = x - cycles[0]
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i] + (y,) + beta[i+1:], reverse=True)
        smaller = tuple(v for j, b in enumerate(moved) if (v := b-l+1+j) > 0)
        sign = (-1)**sum(y < b < x for b in beta)
        ans += sign * chi(smaller, cycles[1:])
    return ans

def numerator(mu, lam, R):
    n = sum(mu)
    A = sum(comb(s, 2) for s in mu)
    H = n + sum(i*s for i, s in enumerate(mu))
    assert R == A+1
    D = A + R*H
    cycles = list(partitions(n, n))
    lower = [a for a in cycles if a != mu and
             all(s <= sum(mu[:i]) for i, s in enumerate(accumulate(a), 1))]
    shapes = lower + [mu]
    m, target = len(lower), lower.index(lam)
    X = [[chi(a, c) for c in cycles] for a in shapes]
    invz = [pow(prod(j**v * factorial(v) for j, v in Counter(c).items()), -1, p)
            for c in cycles]
    # Schur Gram matrix: s_alpha = sum_rho chi_alpha(rho) p_rho / z_rho.
    pairs = [[[(l, x*y) for l, (x, y) in enumerate(zip(X[i], X[j])) if x*y]
              for j in range(m+1)] for i in range(m)]
    hooks = [s-1-j + R*(1+sum(v > j for v in mu[i+1:]))
             for i, s in enumerate(mu) for j in range(s)]

    def evaluate(x):
        y = pow(x, R, p)
        den = [(1-pow(y, j, p)) % p for j in range(1, n+1)]
        if 0 in den:
            return None
        ratios = [0] + [(1-pow(x, j, p))*pow(den[j-1], -1, p) % p
                        for j in range(1, n+1)]
        w = [z * prod(ratios[j] for j in c) % p for c, z in zip(cycles, invz)]
        M = [[sum(a*w[l] for l, a in terms) % p for terms in row] for row in pairs]
        # Orthogonality to all strictly lower Schurs, with [s_mu]P_mu = 1.
        for row in M:
            row[m] = -row[m] % p
        for j in range(m):
            pivot = next((i for i in range(j, m) if M[i][j]), None)
            if pivot is None:
                return None
            M[j], M[pivot] = M[pivot], M[j]
            inv = pow(M[j][j], -1, p)
            for i in range(j+1, m):
                f = M[i][j]*inv % p
                if f:
                    for l in range(j+1, m+1):
                        M[i][l] = (M[i][l] - f*M[j][l]) % p
        sol = [0]*m
        for i in range(m-1, target-1, -1):
            sol[i] = ((M[i][m] - sum(M[i][j]*sol[j] for j in range(i+1, m)))
                      * pow(M[i][i], -1, p)) % p
        return sol[target]*prod(1-pow(x, e, p) for e in hooks) % p

    def horner(coeffs, x):
        y = 0
        for a in reversed(coeffs):
            y = (y*x+a) % p
        return y

    # Interpolate B(x,x^R); (2.5) gives the separate degree bounds A,H.
    coeffs, roots, x = [], [1], 1
    while len(coeffs) <= D:
        x += 1
        value = evaluate(x)
        if value is None:
            continue
        scale = (value-horner(coeffs, x))*pow(horner(roots, x), -1, p) % p
        coeffs.append(0)
        coeffs = [(a+scale*b) % p for a, b in zip(coeffs, roots)]
        roots = [(-x*b+a) % p for b, a in zip(roots+[0], [0]+roots)]
    # Four-variable Schur alternant: at most 4! signed monomials,
    # each with at most 8^n superfillings in (2.5).
    bound = factorial(4)*8**n
    assert len(lam) == 4 and 2*bound < p
    centered = [a if 2*a < p else a-p for a in coeffs]
    assert all(abs(a) <= bound for a in centered)
    return {(d % R, d // R): a for d, a in enumerate(centered) if a}, H

for mu, lam, R in [((4,3,2), (3,3,2,1), 11), ((5,3,2), (3,3,3,1), 15)]:
    B, H = numerator(mu, lam, R)
    n = sum(mu)
    print("mu, lambda, R:", mu, lam, R, "numerator terms:", len(B))
    print("B =", sp.factor(sum(c*q**a*t**b for (a,b), c in B.items())))
    print("h : F(0,0), positive/zero/negative Newton coefficients (i+j<=n-1)")
    for h in range(H+1):
        terms = [(a,b,c) for (a,b), c in B.items() if b <= h]
        def F(u, v):
            r = R+u
            k = r+v+1
            return sum(c*comb((h-b)*k+r-a+n-1, n-1) for a,b,c in terms)
        grid = [[F(u,v) for v in range(n)] for u in range(n)]
        diff = {}
        for i in range(n):
            line = grid[0][:]
            for j in range(n):
                diff[i,j] = line[0]
                line = [b-a for a,b in zip(line, line[1:])]
            grid = [[b-a for a,b in zip(row1,row2)] for row1,row2 in zip(grid,grid[1:])]
        assert all(c == 0 for (i,j),c in diff.items() if i+j >= n)
        vals = [c for (i,j),c in diff.items() if i+j < n]
        print(h, ":", diff[0,0], tuple(sum((c>0)-(c<0) == s for c in vals) for s in (1,0,-1)))
        if min(vals) < 0:
            print("negative basis entries:", [(ij,c) for ij,c in diff.items() if c<0])
            witness = next(((u,v,F(u,v)) for u in range(65) for v in range(65)
                            if F(u,v)<0), None)
            print("actual negative on [0,64]^2:", witness)
```
