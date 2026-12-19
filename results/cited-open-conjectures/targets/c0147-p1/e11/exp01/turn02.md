```python
from functools import cache
from itertools import accumulate
from math import factorial, prod
from collections import Counter
import sympy as sp

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + t for a in range(1, min(n, cap) + 1)
                 for t in parts(n-a, a))

def dominated(lam, beta):
    return all(a <= b for a, b in zip(accumulate(lam), accumulate(beta)))

@cache
def pm(rho, lam):
    # Coefficient of a fixed monomial of weight lam in p_rho.
    if not rho:
        return int(not lam)
    r = rho[-1]
    return sum(pm(rho[:-1], tuple(sorted(
        (x for x in lam[:i] + (a-r,) + lam[i+1:] if x), reverse=True)))
        for i, a in enumerate(lam) if a >= r)

@cache
def kostka(shape, content):
    if not content:
        return int(not shape)
    h = sum(shape) - content[-1]
    lower = shape[1:] + (0,)
    return sum(kostka(t, content[:-1]) for t in parts(h, h)
               if len(t) <= len(shape) and all(
                   a >= b >= c for a, b, c in
                   zip(shape, t + (0,)*(len(shape)-len(t)), lower)))

def solve_integer(A):
    # Bareiss elimination; positive Gram minors require no pivoting.
    m = len(A)
    prev = 1
    for j in range(m-1):
        p = A[j][j]
        assert p > 0
        for i in range(j+1, m):
            a = A[i][j]
            for k in range(j+1, m+1):
                A[i][k] = (p*A[i][k] - a*A[j][k]) // prev
        prev = p
    sol = [0]*m
    for i in reversed(range(m)):
        u = A[i][-1] - sum(A[i][j]*sol[j] for j in range(i+1, m))
        sol[i], rem = divmod(u, A[i][i])
        assert rem == 0
    return sol

def interpolate(vals):
    # Convert the exact Newton interpolant on 0,1,... to the power basis.
    a, f = [], list(vals)
    while f:
        c, rem = divmod(f[0], factorial(len(a)))
        assert rem == 0
        a.append(c)
        f = [y-x for x, y in zip(f, f[1:])]
    p = []
    for j in reversed(range(len(a))):
        p = [a[j]] + p
        for i in range(len(p)-1):
            p[i] -= j*p[i+1]
    return p

def evalp(p, x):
    y = 0
    for c in reversed(p):
        y = y*x + c
    return y

for n in (7, 8, 9):
    shapes = parts(n, n)
    M = sp.Matrix([[pm(rho, lam) for lam in shapes] for rho in shapes])
    V = M.inv()*factorial(n)
    assert all(x.is_Integer for x in V)
    V = [list(map(int, row)) for row in V.tolist()]
    z = [prod(r**a * factorial(a) for r, a in Counter(rho).items())
         for rho in shapes]
    # Clearing (2.1) at t=q^2 needs only L=prod_j(1+q^j)^floor(n/j).
    degL = sum(j*(n//j) for j in range(1, n+1))
    rowtot = Counter()
    for v in range(3, (n-1)//2+1):
        for s in range(2, (n-1)//v+1):
            r = n+1-v*s
            beta = (s+r,) + (s,)*(v-2) + (s-1,)
            idx = [i for i, l in enumerate(shapes) if dominated(l, beta)]
            down = [shapes[i] for i in idx]
            assert down[-1] == beta
            h = [a-j + 2*(1+sum(b >= j for b in beta[i+1:]))
                 for i, a in enumerate(beta) for j in range(1, a+1)]
            D = sum(t-1 for t in h)
            K = [[kostka(a,b) for b in down] for a in down]
            assert all(K[i][i] == 1 and not any(K[i][i+1:])
                       for i in range(len(K)))
            vectors = [V[i] for i in idx]
            samples, polys = [], None
            for q in range(D+degL+1):
                L = prod((1+q**j)**(n//j) for j in range(1,n+1))
                w = [zz*(L//prod(1+q**j for j in rho))
                     for zz, rho in zip(z, shapes)]
                H = prod(t if q == 1 else (q**t-1)//(q-1) for t in h)
                A = []
                for a in vectors[:-1]:
                    aw = [(j, aa*ww) for j, (aa,ww) in enumerate(zip(a,w)) if aa]
                    g = [sum(c*b[j] for j,c in aw) for b in vectors]
                    A.append(g[:-1] + [-H*g[-1]])
                mon = solve_integer(A) + [H]
                schur = mon[:]
                for i in reversed(range(len(down))):
                    for j in range(i):
                        schur[j] -= schur[i]*K[i][j]
                if q <= D:
                    samples.append(schur)
                    if q == D:
                        polys = [interpolate(vals) for vals in zip(*samples)]
                else:
                    assert schur == [evalp(p,q) for p in polys]
            # D+degL+1 agreements prove the cleared orthogonality
            # identities identically for the interpolants, without needing
            # any degree bound on the unknown solution itself.
            for lam, p in zip(down, polys):
                if len(lam) > 2*v:
                    assert not any(p)
                    continue
                rowtot["pairs"] += 1
                rowtot["zero"] += not any(p)
                rowtot["positive_coefficients"] += sum(c > 0 for c in p)
                assert min(p) >= 0
                if beta == (4,2,1) and lam in ((3,2,2),(2,1,1,1,1,1)):
                    x = sp.Symbol("q")
                    print("independent exact result", beta, lam,
                          sp.factor(sum(c*x**i for i,c in enumerate(p))),
                          "ascending coefficients", p, flush=True)
            print("certified", beta, "degree bound of cleared identities",
                  D+degL, "orthogonal to", len(down)-1,
                  "lower monomials", flush=True)
    print("independent totals", n, dict(rowtot), flush=True)
```
