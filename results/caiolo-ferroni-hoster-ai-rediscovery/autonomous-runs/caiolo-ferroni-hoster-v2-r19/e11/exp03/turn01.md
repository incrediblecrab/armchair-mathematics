```python
from fractions import Fraction
from math import comb, factorial
import numpy as np
import sympy as sp

z = sp.Symbol("z")

def balanced(edges, p):
    adj = [[] for _ in range(4)]
    for i, j, g in edges:
        g = g % p if p else Fraction(g)
        inv = pow(g, -1, p) if p else 1 / g
        adj[i].append((j, g))
        adj[j].append((i, inv))
    potential = [None] * 4
    b = 0
    for i in range(4):
        if potential[i] is not None:
            continue
        potential[i] = 1
        stack, consistent = [i], True
        while stack:
            u = stack.pop()
            for v, g in adj[u]:
                a = potential[u] * g
                if p:
                    a %= p
                if potential[v] is None:
                    potential[v] = a
                    stack.append(v)
                elif potential[v] != a:
                    consistent = False
        b += consistent
    return b

def dual_flats(wings, p):
    line = [(0, 1, g) for g in range(1, 11)]
    n = 10 + len(wings)
    ranks = np.empty((1 << len(wings), 1024), dtype=np.int16)
    for mask, row in enumerate(ranks):
        W = [e for i, e in enumerate(wings) if mask >> i & 1]
        # Any two distinct 12 gains force both endpoint potentials to zero.
        row.fill(4 - balanced(W + line[:2], p))
        row[0] = 4 - balanced(W, p)
        for i, e in enumerate(line):
            row[1 << i] = 4 - balanced(W + [e], p)
    ranks = ranks.ravel()
    assert ranks[-1] == 4
    size = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int16)
    d = size - ranks  # dual corank of E\Y
    flat = np.ones(1 << n, dtype=bool)
    for i in range(n):
        k = 1 << i
        a = ranks.reshape(-1, 2*k)
        flat.reshape(-1, 2*k)[:, k:] &= (a[:, k:] == a[:, :k])
    assert flat[0] and flat[-1]
    # Independent constant-term check by the characteristic subset expansion.
    r = int(d[-1])
    mu_abs = int(np.sum(1 - 2*((r + n - size[d == 0]) % 2)))
    return n, r, [np.flatnonzero(flat & (d == j)) for j in range(r+1)], mu_abs

def chow(n, r, levels):
    # Evaluate QH*=R at B and decode its coefficients exactly. In Q^{-1}R
    # there are at most 2^n n! subchains of Boolean maximal chains, each
    # with coefficient l1 norm <= product(j+1) <= 2^n.
    B = 1 << (2*n + factorial(n).bit_length() + 2)
    Q = [(-1)**j * ((B**(j+1)-1)//(B-1)) for j in range(r+1)]
    h = np.zeros(1 << n, dtype=object)
    for j, ids in enumerate(levels):
        h[ids] = (-B)**j
    for k in range(r):
        total = np.zeros_like(h)
        total[levels[k]] = h[levels[k]]
        for i in range(n):
            step = 1 << i
            v = total.reshape(-1, 2*step)
            v[:, step:] += v[:, :step]
        for j in range(k+1, r+1):
            ids = levels[j]
            h[ids] -= Q[j-k] * total[ids]
    value, coeff = int(h[-1]), []
    for _ in range(r+1):
        a = (value + B//2) % B - B//2
        coeff.append(a)
        value = (value-a)//B
    assert value == coeff[-1] == 0
    return coeff[:-1]

def gamma(coeff):
    rem = list(coeff)
    D, out = len(rem)-1, []
    for k in range(D//2+1):
        a = rem[k]
        out.append(a)
        for j in range(D-2*k+1):
            rem[k+j] -= a*comb(D-2*k, j)
    assert not any(rem)
    return sp.Poly.from_list(out[::-1], gens=z, domain=sp.ZZ)

def euler_gamma(m):
    a = [1]
    for n in range(2, m+1):
        a = [(k+1)*(a[k] if k < len(a) else 0)
             + (n-k)*(a[k-1] if k else 0) for k in range(n)]
    return gamma(a)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def certificate(G, E):
    P = G.sqf_part().to_field()
    st = P.sturm()
    sgn = sp.sign
    V = (variations([sgn(f.LC()) * (-1)**f.degree() for f in st]),
         variations([sgn(f.eval(0)) for f in st]),
         variations([sgn(f.LC()) for f in st]))
    # Joint exact isolation orders the Eulerian and test roots and detects
    # coincidences. Sweep from +infinity, crossing roots with multiplicity.
    signs, cur = [], sgn(G.LC())
    for _, mult in reversed(sp.polys.polytools.intervals([E, G])):
        if 0 in mult:
            signs.append(0 if 1 in mult else cur)
        if mult.get(1, 0) % 2:
            cur = -cur
    return P.degree(), V, tuple(signs)

def run(label, wings, p=0, expected=None):
    n, r, levels, mu = dual_flats(wings, p)
    H = chow(n, r, levels)
    G = gamma(H)
    assert H[0] == mu and (expected is None or mu == expected)
    deg_sf, V, signs = certificate(G, euler_gamma(n-5))
    cuts = [0, -sp.Rational(1,75), -sp.Rational(1,13), -sp.Rational(1,3), -1]
    print(label, "n,r,flats =", (n, r, sum(map(len, levels))),
          "gamma ascending =", tuple(reversed(G.all_coeffs())),
          "sqfree degree =", deg_sf, "Sturm(-inf,0,+inf) =", V,
          "Eulerian signs (nearest 0 first) =", signs,
          "deficit =", deg_sf-(V[0]-V[1]), flush=True)
    if n == 16:
        print("  rational separator signs (0,-1/75,-1/13,-1/3,-1,-inf) =",
              tuple(sp.sign(G.eval(c)) for c in cuts) +
              (sp.sign(G.LC())*(-1)**G.degree(),), flush=True)

for t in (1, 2, 3):
    run(f"Q t={t}", [(0,2,1), (1,2,1), (1,2,Fraction(1,2)),
                      (0,3,t), (0,3,2*t), (1,3,1)], expected=254+t)

for t, s in ((1,1), (1,2), (2,2), (2,3)):
    run(f"F11 (t,s)={(t,s)}",
        [(0,2,1), (1,2,1), (0,3,1), (1,3,t), (2,3,s)], p=11)
```
