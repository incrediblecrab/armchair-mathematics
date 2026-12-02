```python
from math import comb, sqrt
from fractions import Fraction
from functools import cache
import numpy as np

def rank(a, b):
    return min(3, min(a, 2) + b)

def cyclic(a, b):
    k = rank(a, b)
    return (not a or rank(a-1, b) == k) and (not b or rank(a, b-1) == k)

@cache
def H(a, b):
    # A dual flat is the complement of a cyclic restriction C of N.
    # The upper interval at that flat is L((N|C)*).
    if not cyclic(a, b):
        if a and rank(a-1, b) < rank(a, b):
            return H(a-1, b)
        return H(a, b-1)
    if a+b == 0:
        return (1,)
    k = a+b-rank(a, b)
    diff = [0]*(k+2)
    for i in range(a+1):
        for j in range(b+1):
            if (i == a and j == b) or not cyclic(i, j):
                continue
            d = k - (i+j-rank(i, j))
            m = (-1 if d % 2 == 0 else 1)*comb(a, i)*comb(b, j)
            # Subtract m_unsigned * (-1)^d * [d+1]_x * H(i,j).
            for e, v in enumerate(H(i, j)):
                z = m*v
                diff[e] += z
                diff[e+d+1] -= z
    p, v = [], 0
    for e in range(k+1):
        v += diff[e]
        p.append(v)
    p[k] += (-1)**k  # RHS of A H = V
    assert p.pop() == 0 and p == p[::-1] and p[0] > 0
    return tuple(p)

@cache
def euler(j):
    if j == 0:
        return (1,)
    p = euler(j-1)
    return tuple((i+1)*(p[i] if i < len(p) else 0)
                 + (j-i)*(p[i-1] if i else 0) for i in range(j))

def uniform(r, n):
    p = [comb(n-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        m = comb(n, j)*comb(n-j-1, r-j-1)
        for e, v in enumerate(euler(j)):
            for u in range(1, r-j):
                p[e+u] += m*v
    return tuple(p)

def gamma(p):
    D = len(p)-1
    g = []
    for i in range(D//2+1):
        g.append(p[i] - sum(c*comb(D-2*j, i-j) for j,c in enumerate(g)))
    assert all(v > 0 for v in g)
    return tuple(g)

def signed_value(p, cut, sign):
    if cut is None:  # -infinity
        return sign*(-1)**(len(p)-1)*p[-1]
    u, v = cut.numerator, cut.denominator
    h, power = p[-1], 1
    for c in p[-2::-1]:
        power *= v
        h = h*u + c*power
    return sign*h

bad = {}
full_vertices = 0
for n in range(12, 51):
    r = n-3
    P = {0: H(0, n), **{s: H(s, n-s) for s in range(3, n)}}
    assert P[0] == uniform(r, n) and P[n-1] == uniform(r, n-1)
    G = {s: gamma(p) for s,p in P.items()}
    d = len(G[0])-1
    roots = np.roots(np.array(G[0][::-1], dtype=float))
    if any(abs(z.imag) > 1e-7*abs(z.real) or z.real >= 0 for z in roots):
        print("Numerical cut proposal unavailable:", n, flush=True)
        continue
    magnitudes = sorted(-z.real for z in roots)
    cuts = [Fraction(0)] + [Fraction(format(-sqrt(u*v), '.7g'))
                            for u,v in zip(magnitudes, magnitudes[1:])] + [None]
    misses, pair_only = [], 0
    for i, cut in enumerate(cuts):
        V = {s: signed_value(g, cut, (-1)**i) for s,g in G.items()}
        if min(V[0], V[n-1]) <= 0:
            misses.append((i, "uniform or near-pencil"))
        for L in range(3, n-1):
            # Remove one longest line. Every remaining line has size
            # s <= n-L+1 and consumes at least C(s-1,2) outside pairs.
            sizes = range(3, min(L, n-L+1)+1)
            B = comb(n,2)-comb(L,2)
            Q = comb(n-L,2)
            pair_ok = V[L] > 0 and all(
                V[L]*comb(s,2) + B*(V[s]-V[0]) > 0 for s in sizes)
            if pair_ok:
                pair_only += 1
                continue
            outside_ok = V[L] > 0 and all(
                V[L]*comb(s-1,2) + Q*(V[s]-V[0]) > 0 for s in sizes)
            if not outside_ok:
                misses.append((i, L))
    full_vertices += len(P)
    bad[n] = misses
    print("n", n, "gamma_degree", d, "failed (cut,longest-line) bounds",
          len(misses), misses[:8], flush=True)
    if n == 12:
        mix = tuple(P[7][j] + 2*(P[4][j]-P[0][j]) + 2*(P[3][j]-P[0][j])
                    for j in range(r))
        print("n=12 uniform gamma", G[0], "cuts", list(map(str,cuts)),
              "mixed h7=1,h4=2,h3=2:", mix, "gamma", gamma(mix), flush=True)

print("basis polynomials checked:", full_vertices)
print("n certified for all realizable spectra:", [n for n,v in bad.items() if not v])
print("unresolved bounds:", {n:v[:20] for n,v in bad.items() if v})
```
