```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(min(n, cap), 0, -1):
        for tail in partitions(n-r, r):
            yield (r,) + tail

def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, len(lam)+1))

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    h = len(lam)
    beta = tuple(a+h-1-i for i, a in enumerate(lam))
    total = 0
    for x in beta:
        y = x-rho[0]
        if y < 0 or y in beta:
            continue
        moved = sorted((y if b == x else b for b in beta), reverse=True)
        nu = tuple(v for i, b in enumerate(moved) if (v := b-h+1+i) > 0)
        sign = (-1)**sum(y < b < x for b in beta)
        total += sign * character(nu, rho[1:])
    return total

def gram(chars, weights):
    size = len(chars)
    G = [[0]*size for _ in chars]
    for i, row in enumerate(chars):
        wrow = [(h, a*weights[h]) for h, a in enumerate(row) if a]
        for j in range(i+1):
            G[i][j] = G[j][i] = sum(v*chars[j][h] for h, v in wrow)
    return G

def factor(G, d):
    A = [list(map(Q, row[:d])) for row in G[:d]]
    L = [[0]*d for _ in range(d)]
    D = []
    for j in range(d):
        pivot = A[j][j]
        assert pivot > 0
        D.append(pivot)
        for i in range(j+1, d):
            L[i][j] = A[i][j]/pivot
        for i in range(j+1, d):
            for h in range(j+1, i+1):
                A[i][h] -= L[i][j]*A[h][j]
    def solve(rhs):
        y = list(rhs)
        for i in range(d):
            y[i] -= sum(L[i][j]*y[j] for j in range(i))
        x = [v/p for v, p in zip(y, D)]
        for i in reversed(range(d)):
            x[i] -= sum(L[j][i]*x[j] for j in range(i+1, d))
        return x
    return solve

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def run(mu):
    n = sum(mu)
    rho = list(partitions(n, n))
    shapes = [a for a in rho if a != mu and dominated(a, mu)] + [mu]
    d = len(shapes)-1
    chars = [[character(a, r) for r in rho] for a in shapes]
    class_sizes = [factorial(n)//prod(j**m*factorial(m) for j, m in Counter(r).items())
                   for r in rho]
    ordinary = gram(chars, class_sizes)
    assert all(x == (factorial(n) if i == j else 0)
               for i, row in enumerate(ordinary) for j, x in enumerate(row))
    print("mu", mu, "inside dominance ideal", d+1, "outside (identically zero)", len(rho)-d-1)

    for k in (3, 4, 5):
        # Remove exp((1-k)*n*z/2), common to every Gram entry.
        # The three matrices are scaled Taylor coefficients at orders 0,2,4,
        # with relative multipliers 1,24,5760 and common multiplier n!*k**n.
        w = [s*k**(n-len(r)) for s, r in zip(class_sizes, rho)]
        h2 = [(1-k*k)*sum(j*j for j in r) for r in rho]
        h4 = [(k**4-1)*sum(j**4 for j in r) for r in rho]
        G = gram(chars, w)
        B = gram(chars, [v*h for v, h in zip(w, h2)])
        C = gram(chars, [v*(5*h*h+2*t) for v, h, t in zip(w, h2, h4)])
        solve = factor(G, d)
        u = solve([-G[i][d] for i in range(d)]) + [Q(1)]
        v = solve([-dot(B[i], u) for i in range(d)]) + [Q(0)]
        w4 = solve([-dot(C[i], u)-10*dot(B[i], v) for i in range(d)]) + [Q(0)]
        for i in range(d):
            assert dot(G[i], u) == 0
            assert dot(G[i], v) + dot(B[i], u) == 0
            assert dot(G[i], w4) + 10*dot(B[i], v) + dot(C[i], u) == 0

        cells = [a-j + k*(1+sum(b >= j for b in mu[i+1:]))
                 for i, a in enumerate(mu) for j in range(1, a+1)]
        c = Q(sum(cells)-n, 2)
        scale = prod(cells)
        b2 = sum(x*x-1 for x in cells)
        b4 = 5*b2*b2 + 2*sum(1-x**4 for x in cells)
        counts = Counter()
        closest = None
        for lam, U, V, W in zip(shapes, u, v, w4):
            M0 = scale*U
            M2 = scale*(V+b2*U)/12
            M4 = scale*(W+10*b2*V+b4*U)/240
            delta = M0*M4-M2*M2
            m = (M0, c*M0, c*c*M0+M2, c**3*M0+3*c*M2,
                 c**4*M0+6*c*c*M2+M4)
            a, b, e, f, g = m
            minors = {"0": a, "1": e, "2": g, "01": a*e-b*b,
                      "02": a*g-e*e, "12": e*g-f*f,
                      "012": a*(e*g-f*f)-b*(b*g-e*f)+e*(b*f-e*e)}
            assert minors["012"] == M2*delta
            neg = {s: str(x) for s, x in minors.items() if x < 0}
            if neg or (M0 == 0 and any(m[1:])):
                counts["failure"] += 1
                print("OBSTRUCTION", mu, lam, k, "raw moments", *map(str, m),
                      "negative principal minors (0-based)", neg)
            elif not any(m):
                counts["zero jet"] += 1
            elif minors["012"] > 0:
                counts["positive definite"] += 1
            else:
                counts["nonzero singular PSD"] += 1
            if M0 > 0 and M2 > 0:
                item = (M0*M4/M2**2, lam, M0, M2, M4)
                if closest is None or item < closest:
                    closest = item
        print("k", k, "center", str(c), "counts", dict(counts))
        if closest:
            ratio, lam, *moments = closest
            print("  minimum M0*M4/M2^2", str(ratio), "at", lam,
                  "centered moments M0,M2,M4", *map(str, moments))

for mu in ((3, 3, 2, 2, 1, 1), (4, 3, 3, 2, 1)):
    run(mu)
```
