```python
from functools import cache
from collections import Counter
from math import factorial, prod
import numpy as np

def parts(n, bound):
    if n == 0:
        yield ()
    for i in range(min(n, bound), 0, -1):
        for rest in parts(n-i, i):
            yield (i,) + rest

@cache
def chi(lam, tau):
    if not tau:
        return int(not lam)
    r, rest = tau[0], tau[1:]
    b = tuple(v+len(lam)-1-i for i, v in enumerate(lam))
    ans = 0
    for i, h in enumerate(b):
        t = h-r
        if t < 0 or t in b:
            continue
        moved = sorted(b[:i]+b[i+1:]+(t,), reverse=True)
        nu = tuple(w for j, v in enumerate(moved) if (w := v-len(b)+1+j) > 0)
        ans += (-1)**sum(t < z < h for z in b) * chi(nu, rest)
    return ans

def bracket_product(ns):
    f = [1]
    for h in ns:
        g = [0]*(len(f)+h-1)
        acc = 0
        for d in range(len(g)):
            if d < len(f):
                acc += f[d]
            if d >= h:
                acc -= f[d-h]
            g[d] = acc
        f = g
    return f

def audit(a, m):
    mu = (m+2*a+2, m+a, m)
    lam = (m+a,)*3 + (2,)
    n = sum(mu)
    cells = [width-j+2*(1+sum(v >= j for v in mu[i+1:]))
             for i, width in enumerate(mu) for j in range(1, width+1)]
    C = bracket_product(cells)  # Normalizing factor from (1.1).
    remaining = cells.copy()
    for h in (m+1, a+3, 2*a+5, m+2*a+7):
        remaining.remove(h)
    pred = [0]*(a+2) + bracket_product(remaining+[a+5, 3, m-1, m+2*a+5])

    # H is the inverse Schur Gram matrix of (2.1) at t=q^2.
    # Only its columns I={nu >=lex mu} and rows I plus lam are needed.
    allp = list(parts(n, n))
    I = allp[:allp.index(mu)+1]
    r = len(I)
    H = [np.zeros((r+1, r), dtype=object) for _ in range(n+1)]
    fac = factorial(n)
    for tau in allp:
        z = prod(h**v*factorial(v) for h, v in Counter(tau).items())
        chars = np.array([chi(nu, tau) for nu in I+[lam]], dtype=object)
        outer = np.outer(chars, chars[:-1]) * (fac//z)
        weight = [1]
        for j in tau:
            weight = [x+y for x, y in zip(weight+[0]*j, [0]*j+weight)]
        for j, w in enumerate(weight):
            if w:
                H[j] += w*outer
    for A in H:
        assert not np.any(A % fac)
        A //= fac
    assert np.array_equal(H[0][:-1], np.eye(r, dtype=object))
    assert not np.any(H[0][-1])

    # Solve H_II U = C e_mu as formal series.  H_lam,I U is the exact
    # desired Schur coefficient: triangularity forces zeros above mu,
    # and multiplying by H^{-1} forces orthogonality below mu.
    # Cramer's rule bounds the degree of the *cleared difference* by end.
    # Thus agreement to this order proves polynomial identity, not a prefix.
    end = r*n + max(len(C), len(pred))-1
    U, got = [], []
    for d in range(end+1):
        w = np.zeros(r+1, dtype=object)
        for j in range(1, min(n, d)+1):
            w += H[j] @ U[d-j]
        u = -w[:-1]
        if d < len(C):
            u[-1] += C[d]
        U.append(u)
        got.append(w[-1])

    assert got == pred+[0]*(end+1-len(pred)), (a, m, "Gram mismatch")
    mid = (len(C)-1)//2
    print("a,m =", (a,m), "mu =", mu, "lambda =", lam,
          "cleared-degree bound =", end, "support =", (a+2,len(pred)-1),
          "edge =", got[a+2:a+6], "degree", mid, "coefficient =", got[mid],
          "negative count =", sum(x < 0 for x in got), flush=True)

for a, m in [(2,2), (3,2), (2,3)]:
    audit(a, m)
```
