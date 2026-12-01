```python
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

u = sp.Symbol("u")

def setup(a, b):
    # Coordinate order A,B,E,F,C,D; cap[i] also indexes the full-block state.
    cap = (2*a, 2*a, 2*b, 2*b, 2*(a+b), 2*(a+b))
    shape = tuple(c+1 for c in cap)
    grid = np.indices(shape, dtype=np.int16)
    def layer(S, mask):
        T = S & mask
        k = T.bit_count()
        return (0 if k == 0 else 2 if k == 1 else
                3 if k == 2 and T != 48 else 4)
    f = [a*layer(S, 51) + b*layer(S, 60) for S in range(64)]
    assert all(f[S] + f[T] >= f[S|T] + f[S&T] and f[S|T] >= f[S]
               for S in range(64) for T in range(64))
    assert (sum(f[S] for S in (3,17,33,18,34))
            - sum(f[S] for S in (1,2,19,35,48))) == -a
    rank = np.full(shape, f[63], dtype=np.int16)
    for S in range(64):
        v = np.full(shape, f[S], dtype=np.int16)
        for i in range(6):
            if not (S >> i) & 1:
                v += grid[i]
        np.minimum(rank, v, out=rank)
    flat = np.ones(shape, dtype=bool)
    for i in range(6):
        np.moveaxis(flat, i, 0)[:-1] &= np.diff(np.moveaxis(rank, i, 0), axis=0) == 1
    r = f[63]
    levels = [np.flatnonzero(flat & (rank == j)) for j in range(r+1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [rank.size-1]
    print("a,b", (a,b), "flat profiles by rank", [len(v) for v in levels], flush=True)

    def evaluate(s, t):
        n = (*cap[:4], cap[4]+s, cap[5]+t)
        # Pack x-coefficients into digits. An absolute coefficient of H* is
        # bounded by 2*(r+1)^(1+sum(n))*2^r: assign each element its entry
        # step in a chain; products of geometric sums have l1 norm <= 2^r.
        X = 1 << ((1+sum(n))*(r+1).bit_length() + r + 2)
        ker = [(-1)**(k+1) * ((X**(k+1)-1)//(X-1)) for k in range(r+1)]
        F = np.zeros(rank.size, dtype=object)
        F[0] = 1
        H = revH = 0
        for j in range(r):
            W = np.zeros(shape, dtype=object)
            W.reshape(-1)[levels[j]] = F[levels[j]]
            # Six one-coordinate binomial transforms give all containment sums.
            for i,c in enumerate(cap):
                U = np.moveaxis(W, i, 0)
                for y in range(c, 0, -1):
                    ny = n[i] if y == c else y
                    U[y] += U[0]
                    for z in range(1, y):
                        U[y] += comb(ny, z)*U[z]
            w = W.reshape(-1)
            for k in range(j+1, r+1):
                ix = levels[k]
                F[ix] += ker[k-j]*w[ix]
            H += (-X)**(r-j)*w[-1]
            revH += (-1)**(r-j)*w[-1]
        H += F[-1]
        assert X*H == revH + F[-1]
        h = []
        for _ in range(r):
            H, digit = divmod(H, X)
            h.append(digit)
        assert H == 0 and h == h[::-1] and min(h) > 0

        # Independent constant term from the alternating sum of spanning subsets.
        wt = np.ones(shape, dtype=object)
        for i,c in enumerate(cap):
            p = [(-1)**k*comb(n[i], k) for k in range(c)]
            p.append((-1)**c*comb(n[i]-1, c-1))
            sh = [1]*6
            sh[i] = c+1
            wt *= np.array(p, dtype=object).reshape(sh)
        assert h[0] == (-1)**r * sum(wt[rank == r])
        d = r-1
        g = []
        for k in range(d//2+1):
            g.append(h[k] - sum(g[l]*comb(d-2*l, k-l) for l in range(k)))
        assert min(g) > 0
        return tuple(h), tuple(g)
    return cap[-1]-1, evaluate

def family(a, b):
    L, evaluate = setup(a,b)
    grid = {}
    gridcounts = []
    for s,t in sorted(combinations_with_replacement(range(L+1), 2),
                      key=lambda st: (max(st), st)):
        h, g = evaluate(s,t)
        grid[s,t] = grid[t,s] = g
        if t <= 2:
            P = sp.Poly.from_list(list(g[::-1]), gens=u, domain=sp.ZZ)
            Q = P.sqf_part()
            c = int(Q.count_roots(-sp.oo, 0))
            gridcounts.append((s,t,Q.degree(),c))
            print("grid", (a,b,s,t), "gamma", g, "square-free degree, negative roots",
                  (Q.degree(), c), flush=True)
            if s == t == 0 or c < Q.degree():
                print("full H*", h, flush=True)

    m = len(grid[0,0])-1
    rows = {}
    for i in range(L+1):
        for j in range(L+1):
            row = tuple(sum((-1)**(i+j-k-l)*comb(i,k)*comb(j,l)*grid[k,l][p]
                            for k in range(i+1) for l in range(j+1))
                        for p in range(m+1))
            if any(row):
                rows[i,j] = row
    for s,t in [(L+3,L+1),(2,0)]:
        h,g = evaluate(s,t)
        assert g == tuple(sum(comb(s,i)*comb(t,j)*row[p] for (i,j),row in rows.items())
                          for p in range(m+1))
    print("Newton rows, upper triangle (symmetry understood):",
          {ij:v for ij,v in rows.items() if ij[0] <= ij[1]}, flush=True)

    # Search for common cuts for every Newton row, with the constant row strict.
    candidates = sorted({Fraction(p,q) for p in range(1,49) for q in range(1,129)}
                        | {Fraction(2)**k for k in range(-20,11)})
    def bounds(c, sign):
        p,q = c.numerator,c.denominator
        weights = [sign*(-p)**k*q**(m-k) for k in range(m+1)]
        vals = {ij:sum(v*x for v,x in zip(row,weights)) for ij,row in rows.items()}
        return min(vals.values()), vals[0,0]
    def simple(c):
        p,q = c.numerator,c.denominator
        dyadic_power = p & (p-1) == 0 and q & (q-1) == 0
        return (not dyadic_power, max(p,q), p+q)
    bands = []
    for c in candidates:
        lo,base = bounds(c,1)
        if lo >= 0 and base > 0:
            sign = 1
        else:
            lo,base = bounds(c,-1)
            sign = -1 if lo >= 0 and base > 0 else 0
        if not bands or bands[-1][0] != sign:
            bands.append((sign,[]))
        bands[-1][1].append(c)
    cuts = []
    for sign, band in bands:
        if len(cuts) < m-1 and sign == (-1)**(len(cuts)+1):
            cuts.append(min(band, key=simple))
    print("certificate", (a,b), "degree bound per parameter", L,
          "nonzero rows", len(rows), "min endpoint coefficients",
          (min(v[0] for v in rows.values()), min(v[-1] for v in rows.values())),
          "cuts (magnitude, signed min, signed constant row)",
          [(str(c),*bounds(c,(-1)**k)) for k,c in enumerate(cuts,1)],
          "complete", len(cuts) == m-1, flush=True)

for a,b in [(1,1),(1,2)]:
    family(a,b)
```
