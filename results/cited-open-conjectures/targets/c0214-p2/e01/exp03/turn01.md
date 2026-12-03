```python
from math import comb, factorial, prod, floor
from fractions import Fraction
import sympy as sp

x = sp.Symbol("n")

def lattice(L, M):
    M = M + (0,) * (len(L) - len(M))
    states = []
    def visit(prefix):
        r = len(prefix)
        if r == len(L):
            states.append(prefix)
            return
        hi = min(L[r], max(0, prefix[-1] - 1)) if r else L[0]
        for a in range(M[r], hi + 1):
            visit(prefix + (a,))
    visit(())
    idx = {p: i for i, p in enumerate(states)}
    edges = [[] for _ in L]
    for j, p in enumerate(states):
        for r in range(len(L)):
            if p[r] > M[r]:
                i = idx.get(p[:r] + (p[r] - 1,) + p[r+1:])
                if i is not None:
                    edges[r].append((i, j))
    def zeta(v, reverse=False):
        w = v.copy()
        if reverse:
            for row in reversed(edges):
                for i, j in reversed(row):
                    w[i] += w[j]
        else:
            for row in edges:
                for i, j in row:
                    w[j] += w[i]
        return w
    return states, zeta

def marked(L, M):
    states, zeta = lattice(L, M)
    d, N = sum(L) - sum(M), len(states)
    cut = next(i for i, p in enumerate(states) if p[0] == L[0])
    v = [1] + [0] * (N - 1)
    crossings = []
    for s in range(1, d + 1):
        w = zeta(v)
        crossings.append((s, w[cut:]))
        v = [a-b for a, b in zip(w[:cut], v[:cut])] + [0] * (N-cut)
        if not any(v):
            break
    A = [[0] * (k+1) for k in range(d+1)]
    v = [0] * (N-1) + [1]
    for h in range(d):
        post = v[cut:]
        for s, cross in crossings:
            if s+h <= d:
                A[s+h][s] = sum(a*b for a, b in zip(cross, post))
        w = zeta(v, True)
        v = [0]*cut + [a-b for a, b in zip(w[cut:], post)]
        if not any(v):
            break
    assert A[1][1] == 1 and sum(A[d]) > 0
    return A, N

def times_linear(p, c):
    return [a + c*b for a, b in zip([0]+p, p+[0])]

def evaluate(p, a):
    v = 0
    for c in reversed(p):
        v = v*a+c
    return v

def residual(A):
    # q[r][j] = [t^r n^j] (d-1)! (n+d)! Omega_n(t) / (t(t+1)...(t+n)).
    d = len(A)-1
    F = factorial(d-1)
    rise = [[1]]
    for h in range(1, d):
        rise.append(times_linear(rise[-1], h))
    q = [[] for _ in range(d)]
    fall = [1]
    for k in range(1, d+1):
        w = [0]*k
        for s in range(1, k+1):
            h = k-s
            a = A[k][s] * (F // factorial(h))
            if a:
                for j, c in enumerate(rise[h]):
                    w[j] += a*c
        for r, u in enumerate(fall):
            old = times_linear(q[r], k) if q[r] else [0]*k
            q[r] = [a+u*b for a, b in zip(old, w)]
        fall = times_linear(fall, -k)
    assert all(c % F == 0 for c in q[0])
    return q, [c//F for c in q[0]]

def test(L, M, detail=False, verify=False):
    assert L[0] == L[1]+1 and M[0] < L[0]
    A, N = marked(L, M)
    d = len(A)-1
    if verify:
        # Count directly on the extended diagram, without marking any cell.
        n = 2
        states, zeta = lattice((L[0]+n,)+L[1:], M)
        v = [1]+[0]*(len(states)-1)
        W = [sum(a*comb(n+k-s, n) for s, a in enumerate(row))
             for k, row in enumerate(A)]
        for t in range(d+n+1):
            assert v[-1] == sum(w*comb(t+n, n+k) for k, w in enumerate(W))
            v = zeta(v)
    q, P = residual(A)
    while len(P)>1 and not P[-1]:
        P.pop()
    p = sp.Poly.from_list(P[::-1], x, domain=sp.ZZ)
    if P[0] > 0 and min(P) >= 0:
        roots = []
    elif p.is_zero:
        roots = None
    else:
        roots = p.intervals(inf=0, eps=sp.Rational(1, 4))
    points = {0}
    for (lo, hi), mult in roots or []:
        for a in (floor(lo), floor(hi)):
            points.update(i for i in (a-1, a, a+1, a+2) if i >= 0)
    for n in sorted(points):
        v = evaluate(P, n)
        if v < 0:
            print("COUNTEREXAMPLE", (L[0]+n,)+L[1:], M, "arm", n,
                  "degree", 1, "coefficient", Fraction(v, prod(n+j for j in range(1,d+1))),
                  "root intervals", roots, flush=True)
            return False
    # If every entry is nonnegative this proves ALL t coefficients
    # nonnegative at ALL nonnegative arm lengths, not merely sampled lengths.
    mixed = sum(min(row) < 0 for row in q)
    if mixed:
        for n in (*range(25), 32, 48, 64):
            v = [evaluate(row, n) for row in q]
            for j in range(1, n+1):
                v = times_linear(v, j)
            for r, c in enumerate(v, 1):
                if c < 0:
                    print("COUNTEREXAMPLE", (L[0]+n,)+L[1:], M, "arm", n,
                          "degree", r, "coefficient", Fraction(c, factorial(d-1)*factorial(n+d)),
                          flush=True)
                    return False
    print(L, M, "cells", d, "ideals", N, "degP", p.degree(),
          "nonnegative roots", roots, "mixed residual rows", mixed,
          "linear(n=0)", Fraction(P[0], factorial(d)) if detail else "-", flush=True)
    if detail and d <= 16:
        print("reduced linear coefficient:",
              sp.factor(sp.cancel(p.as_expr()/prod(x+j for j in range(1,d+1)))), flush=True)
    return True

cases = [((7,6,4,2), (3,1))]
cases += [((b+2,b+1,b,3,1), (b,2)) for b in (*range(5,21),24,30)]
cases += [((9,8,6,4,2),(4,2)), ((11,10,8,5,2),(6,3,1)),
          ((12,11,9,6,3),(7,3)), ((12,11,10,8,6),(10,2)),
          ((14,13,11,7,3),(8,4,1)), ((16,15,12,8,4),(9,4))]
for i, (L, M) in enumerate(cases):
    if not test(L, M, detail=i in (0,1,6,16), verify=i in (0,1)):
        break
```
