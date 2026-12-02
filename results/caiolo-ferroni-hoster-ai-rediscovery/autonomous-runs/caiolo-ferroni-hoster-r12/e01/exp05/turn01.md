```python
from itertools import product
from math import comb, prod, lcm
from fractions import Fraction
import numpy as np
import sympy as sp

def build_solver(r):
    f = [0 if s == 0 else 4 if s.bit_count() == 1 else
         (r+4)//2 if s.bit_count() == 2 and s != 12 else r
         for s in range(16)]
    assert all(f[a] + f[b] >= f[a & b] + f[a | b]
               for a, b in product(range(16), repeat=2))
    assert all(f[a] <= f[a | b] for a, b in product(range(16), repeat=2))
    # A full block can be represented by 4 for rank tests: including its
    # index in the minimizing mask costs at most 4.
    def rank(u):
        return min(f[s] + sum(u[i] for i in range(4) if not (s >> i & 1))
                   for s in range(16))
    ranks = {u: rank(u) for u in product(range(5), repeat=4)}
    flats = sorted(((h, u) for u, h in ranks.items()
                    if all(a == 4 or ranks[u[:i]+(a+1,)+u[i+1:]] > h
                           for i, a in enumerate(u))), reverse=True)
    assert flats[0] == (r, (4,)*4) and flats[-1] == (0, (0,)*4)

    keys, rows = {}, []
    for j, (h, u) in enumerate(flats):
        row = []
        for k, (hv, v) in enumerate(flats[:j]):
            if all(a <= b for a, b in zip(u, v)):
                key = tuple((i, a, b) for i, (a, b) in enumerate(zip(u, v))
                            if a < b < 4)
                row.append((k, hv-h, keys.setdefault(key, len(keys))))
        rows.append((r-h, row))

    gdeg = (r-1)//2
    xs = range(gdeg+1)
    mat = sp.Matrix([[x**i * (1+x)**(r-1-2*i) for i in xs] for x in xs])
    inv = mat.inv()
    den = lcm(*(int(z.q) for z in inv))
    transform = [[int(den*inv[i,j]) for j in xs] for i in xs]
    def solve(ns, check=False):
        weights = [prod(comb(ns[i]-a, b-a) for i, a, b in key) for key in keys]
        def eval_H(x):
            # Props. 4.6-4.7: A H* = Z, A_d=(-1)^d [d+1]_x, Z_d=(-x)^d.
            A = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(r+1)]
            Z = [(-x)**d for d in range(r+1)]
            H = []
            for co, row in rows:
                H.append(Z[co] - sum(A[d]*weights[i]*H[k] for k,d,i in row))
            return H[-1]
        vals = [eval_H(x) for x in xs]
        nums = [sum(a*b for a,b in zip(row, vals)) for row in transform]
        assert all(z % den == 0 for z in nums)
        g = tuple(z//den for z in nums)
        if check:
            x = -3
            assert eval_H(x) == sum(v*x**i*(1+x)**(r-1-2*i) for i,v in enumerate(g))
        return g
    print("rank", r, "flat orbits by rank",
          [sum(h == j for h,u in flats) for j in range(r+1)], flush=True)
    return solve

def newton(a, axes):
    a = a.copy()
    for axis in range(axes):
        b = np.moveaxis(a, axis, 0)
        for k in range(1, len(b)):
            b[k:] = b[k:] - b[k-1:-1]
    return a

def eval_axis(a, axis, offsets):
    b = np.moveaxis(a, axis, 0)
    W = np.array([[comb(x,k) if k <= x else 0 for k in range(len(b))]
                  for x in offsets], dtype=object)
    c = (W @ b.reshape(len(b), -1)).reshape((len(W),) + b.shape[1:])
    return np.moveaxis(c, 0, axis)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def sign_counts(a):
    return tuple(int(np.count_nonzero(a*s > 0)) for s in (1,-1)) + (int(np.count_nonzero(a == 0)),)

for r, base, deg, dim in [(6,6,3,4), (8,5,6,2)]:
    solve = build_solver(r)
    blocks = (lambda p: tuple(p)) if r == 6 else (lambda p: (p[0],p[0],p[1],p[1]))
    grid = np.empty((deg+1,)*dim + (r//2,), dtype=object)
    origin = (0,)*dim
    for p in np.ndindex(grid.shape[:-1]):
        grid[p] = solve(blocks(tuple(base+i for i in p)), check=(p == origin))
    coeff = newton(grid, dim)
    g0 = tuple(grid[origin])
    print("base gamma", g0, "base discriminant", disc(g0))
    print("gamma Newton signs (+,-,0)", [sign_counts(v) for v in np.moveaxis(coeff,-1,0)])

    # A chain chooses at most 3 individual points per block before it becomes
    # full, giving degrees <=3 per independent size, <=6 for paired sizes.
    n = (2 if r == 6 else 4)*deg + 1
    ext = coeff
    for axis in range(dim):
        ext = eval_axis(ext, axis, range(n))
    D = disc(np.moveaxis(ext, -1, 0))
    DC = newton(D, dim)
    nz = [z for z in DC.flat if z]
    print("discriminant Newton shape", DC.shape, "signs (+,-,0)", sign_counts(DC),
          "min/max nonzero", (min(nz), max(nz)))
    bad = [p for p in np.ndindex(D.shape) if D[p] < 0]
    if bad:
        p = bad[0]
        print("COUNTEREXAMPLE", blocks(tuple(base+i for i in p)), tuple(ext[p]), D[p])

    # Look for fixed rational root separators valid coefficientwise on the
    # entire parameter orthant, not just at the interpolation nodes.
    gs = np.moveaxis(coeff, -1, 0)
    for t in (Fraction(-4), Fraction(-1), Fraction(-1,4), Fraction(-1,8),
              Fraction(-1,16), Fraction(-1,32), Fraction(-1,64), Fraction(0)):
        a,b = t.as_integer_ratio()
        P = sum(g*a**i*b**(len(gs)-1-i) for i,g in enumerate(gs))
        if (min(P.flat) >= 0 and P[origin] > 0) or (max(P.flat) <= 0 and P[origin] < 0):
            print("uniform sign at", t, "+" if P[origin] > 0 else "-",
                  "scaled value at origin", P[origin])
    test = (6,17,31,104) if r == 6 else (23,37)
    v = coeff
    for axis,p in enumerate(test):
        v = eval_axis(v, axis, [p-base])
    predicted = tuple(v.reshape(-1))
    assert predicted == solve(blocks(test), check=True)
    print("off-grid", blocks(test), "gamma", predicted, "disc", disc(predicted), flush=True)
```
