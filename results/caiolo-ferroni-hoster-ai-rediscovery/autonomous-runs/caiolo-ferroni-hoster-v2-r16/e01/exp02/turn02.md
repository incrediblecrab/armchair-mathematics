```python
from itertools import accumulate
from math import comb, factorial
import sympy as sp

def chow(r, m):
    B, w = [[1]], [1]
    for i in range(1, r + 1):
        a = 1 + (i - 1)*m
        w = [a*v + u for v, u in zip(w + [0], [0] + w)]
        delta = [0]*(i + 1)
        for j, b in enumerate(B):
            if i - j >= 2:
                for k, c in enumerate(b):
                    v = w[j]*c
                    delta[k + 1] += v
                    delta[k + i - j] -= v
        B.append(list(accumulate(delta[:-1])))
    h = [0]*r
    for v, b in zip(w, B):
        for k, c in enumerate(b):
            h[k] += v*c
    assert h == h[::-1] and h[0] == w[0]
    return h

def gamma(h):
    h = h.copy()
    n = len(h) - 1
    g = []
    for k in range(n//2 + 1):
        g.append(h[k])
        for j in range(n - 2*k + 1):
            h[k+j] -= g[-1]*comb(n - 2*k, j)
    assert not any(h)
    return g

def interpolate(vals):
    # Input p(0),...,p(D+1) for an integer polynomial of degree <= D.
    dif = list(vals)
    coeff = []
    for k in range(len(vals) - 1):
        a, rem = divmod(dif[0], factorial(k))
        assert rem == 0
        coeff.append(a)
        dif = [v-u for u, v in zip(dif, dif[1:])]
    assert dif == [0]
    p = []
    for k in reversed(range(len(coeff))):
        p = [u - k*v for u, v in zip([0] + p, p + [0])]
        p[0] += coeff[k]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def hermite_coeffs(h):
    n, a = len(h)-1, h[-1]
    ap = [a**k for k in range(2*n - 1)]
    # T[k] = a^k times the kth Newton sum of H.
    T = [n]
    for k in range(1, 2*n - 1):
        v = sum(h[n-j]*ap[j-1]*T[k-j] for j in range(1, min(n,k-1)+1))
        if k <= n:
            v += k*h[n-k]*ap[k-1]
        T.append(-v)
    C = sp.Matrix(n, n, lambda i,j: ap[2*n-2-i-j]*T[i+j])
    cp = (-C).charpoly().all_coeffs()
    out = []
    for j in range(1, n+1):
        # C = a^(2n-2) Hermite. A principal j-minor of Hermite has
        # denominator at most a^E, E=2*((n-j)+...+(n-1)).
        v, rem = divmod(int(cp[j]), a**(j*(j-1)))
        assert rem == 0
        out.append(v)
    return out

# Each h_i has degree <= n=r-1 in m. Thus for e_j = [z^(n-j)]
# det(zI+Hermite), a^E e_j is integral of degree <= nE.
# Determine the full polynomials, not just signs at sampled integers.
for r in (6, 7, 8, 9):
    n = r - 1
    exps = [j*(2*n-j-1) for j in range(1, n+1)]
    D = n*max(exps)
    rows = [hermite_coeffs(chow(r, 1+s)) for s in range(D+2)]
    stats = []
    for j, E in enumerate(exps):
        p = interpolate([v[j] for v in rows[:n*E+2]])
        assert sum(c*(D+1)**k for k,c in enumerate(p)) == rows[-1][j]
        stats.append((len(p)-1, sum(c < 0 for c in p), sum(c == 0 for c in p)))
    print("r =", r, "cleared Hermite coefficients in s=m-1:",
          "(degree, #negative, #zero) by j =", stats, flush=True)

# Small independently checkable parameter certificates: signs at fixed
# rational t, using ordinary coefficients in s=m-1. The last row is
# the leading gamma coefficient, giving the sign at -infinity.
for r, pts in ((6, [(0,1),(1,4)]), (8, [(0,1),(1,8),(1,1)])):
    gs = [gamma(chow(r, 1+s)) for s in range(r+1)]
    d = len(gs[0])-1
    for a,b in pts + [(1,0)]:
        vals = [sum(c*(-a)**k*b**(d-k) for k,c in enumerate(g)) for g in gs]
        p = interpolate(vals)
        print("r", r, "t", ("-infinity (signed leading coefficient)" if not b else f"-{a}/{b}"),
              "cleared evaluation, ascending in m-1:", p)
```
