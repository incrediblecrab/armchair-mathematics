```python
from itertools import product, permutations
from math import comb, prod
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

z = sp.Symbol("z")
I = range(4)

def gamma_table(v):
    r = sum(v)
    c = tuple(v[i] + v[(i+1) % 4] for i in I)
    base = tuple(x+1 for x in c)
    hall = []
    for J in product(range(2), repeat=4):
        outside = tuple(i for i in I if not J[i])
        slots = sum(v[i] for i in I if J[i] or J[(i-1) % 4])
        hall.append((outside, slots))

    def rank(k):
        return min(b + sum(k[i] for i in A) for A, b in hall)

    # The marker c_i means the entire type: c_i copies already span it.
    box = list(product(*(range(x+1) for x in c)))
    ranks = {k: rank(k) for k in box}
    flats = sorted((p, k) for k, p in ranks.items() if all(
        k[i] == c[i] or ranks[k[:i] + (k[i]+1,) + k[i+1:]] > p for i in I))
    assert flats[-1] == (r, c)
    print("blocks", v, "candidates", len(box), "flat orbits by rank",
          sorted(Counter(p for p, k in flats).items()), flush=True)

    # Store coefficients in prod_i binom(n_i-base_i, a_i), with x last.
    # A variable factor binom(n_i,h_i) occurs only when type i first
    # becomes full. At that step Vandermonde introduces its Newton axis.
    W = {}
    for i in I:
        for h in range(c[i]):
            shape = [1]*5
            shape[i] = c[i]
            W[i, h] = np.array(
                [comb(base[i], h-a) if a <= h else 0 for a in range(c[i])],
                dtype=object).reshape(shape)

    F = {}
    for p, k in flats:
        shape = tuple(c[i] if k[i] == c[i] else 1 for i in I)
        if p == 0:
            F[k] = np.ones(shape+(1,), dtype=object)
            continue
        B = [np.zeros(shape+(j+1,), dtype=object) for j in range(p)]
        for h in product(*(range(ki+1) for ki in k)):
            if h not in F:
                continue
            P = F[h]
            factor = 1
            for i in I:
                if k[i] < c[i]:
                    factor *= comb(k[i], h[i])
                elif h[i] < c[i]:
                    P = P * W[i, h[i]]
            B[ranks[h]] += P if factor == 1 else factor*P

        A = np.zeros(shape+(p+1,), dtype=object)
        for j, P in enumerate(B):
            gap = p-j
            Q = P if gap % 2 else -P
            for e in range(gap+1):
                A[..., e:e+j+1] += Q
        F[k] = A

    H = A.copy()
    xH = A.copy()
    for j, P in enumerate(B):
        gap = r-j
        Q = -P if gap % 2 else P
        H[..., gap:] += Q
        xH[..., :j+1] += Q
    assert np.all(H[..., -1] == 0) and np.all(xH[..., 0] == 0)
    H = H[..., :-1]
    assert np.array_equal(H, xH[..., 1:]) and np.array_equal(H, H[..., ::-1])
    q = r-1
    G = []
    for j in range(q//2+1):
        Gj = H[..., j].copy()
        for i in range(j):
            Gj -= comb(q-2*i, j-i)*G[i]
        G.append(Gj)
    return c, {a: tuple(int(Gj[a]) for Gj in G) for a in np.ndindex(c)}

def chow(g, q):
    return tuple(sum(b*comb(q-2*i, j-i) for i, b in enumerate(g)
                     if i <= j <= q-i) for j in range(q+1))

def sturm(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    s = P.sqf_part()
    seq = s.sturm()
    def variations(vals):
        signs = [int(sp.sign(a)) for a in vals if a]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (P.degree(), s.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.TC() for f in seq]))

def cut_certificate(rows, base_row):
    # Positive combinations preserve a sign if all rows have it weakly
    # and the always-present base row has it strictly.
    d = len(base_row)-1
    if min(g[0] for g in rows) < 0 or min(g[-1] for g in rows) < 0:
        return None
    if min(base_row[0], base_row[-1]) <= 0:
        return None
    for resolution in (1, 16, 128):
        cuts = sorted({Fraction(m, resolution)*Fraction(2)**e
                       for e in range(-22, 12)
                       for m in range(resolution, 2*resolution)})
        found = []
        for u in cuts:
            sgn = (-1)**(len(found)+1)
            w = [sgn*(-u.numerator)**i*u.denominator**(d-i) for i in range(d+1)]
            def val(g):
                return sum(a*b for a, b in zip(w, g))
            if val(base_row) > 0 and all(val(g) >= 0 for g in rows):
                found.append((-u, min(val(g) for g in rows), val(base_row)))
                if len(found) == d-1:
                    return found
    return None

for v in ((1,2,2,4), (1,2,3,5)):
    c, T = gamma_table(v)
    q = sum(v)-1
    zero = (0,0,0,0)
    stats = Counter()
    grid = []
    for i, j in permutations(I, 2):
        terms = [(a[i], a[j], g) for a, g in T.items()
                 if all(a[k] == 0 for k in I if k not in (i,j)) and any(g)]
        for t in (2,4,8,16,64):
            g = tuple(sum(comb(t,b)*comb(t*t,e)*row[k] for b,e,row in terms)
                      for k in range(q//2+1))
            test = sturm(g)
            stats[test] += 1
            grid.append(g)
            if (i,j,t) in ((0,1,2),(0,2,2)):
                print("checkpoint (1-based)", (i+1,j+1,t), "gamma", g,
                      "H*", chow(g,q), flush=True)
            if test[2]-test[3] < test[1] or min(g) <= 0:
                print("INSPECT", v, i+1, j+1, t, g, chow(g,q), test, flush=True)
    print("grid Sturm (degree,squarefree degree,V(-inf),V(0))", dict(stats),
          "distinct", len(set(grid)), flush=True)
    rows = [g for g in T.values() if any(g)]
    print("nonzero Newton rows", len(rows), "of", prod(c),
          "min constant/leading", min(g[0] for g in rows), min(g[-1] for g in rows),
          flush=True)
    cert = cut_certificate(rows, T[zero])
    print("all multiplicities certificate (cut,min signed scaled value,base value)",
          cert, flush=True)
    if cert is None:
        for i in I:
            for j in range(i+1, 4):
                rows2 = [g for a,g in T.items() if any(g) and
                         all(a[k] == 0 for k in I if k not in (i,j))]
                print("two varying types", i+1, j+1,
                      cut_certificate(rows2,T[zero]), flush=True)
```
