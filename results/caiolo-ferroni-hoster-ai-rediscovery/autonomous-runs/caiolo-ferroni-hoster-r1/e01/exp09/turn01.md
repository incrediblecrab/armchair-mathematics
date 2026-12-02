```python
from math import comb
import numpy as np
import sympy as sp

# A,B,C,D are consecutive pairs. CD is the unique pair-union that is a basis.
exceptional = {15, 51, 195, 60, 204}

def vamos(mask):
    return min(4, mask.bit_count()) - int(mask in exceptional)

def flat_layers(q):
    cap = 16 // q
    shape = (cap + 1,) * q
    coords = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, 8, dtype=np.int16)
    for J in range(1 << q):
        mask = J if q == 8 else sum(3 << (2*i) for i in range(4) if J >> i & 1)
        cost = np.full(shape, 2 * vamos(mask), dtype=np.int16)
        for i in range(q):
            if not (J >> i & 1):
                cost += coords[i]
        np.minimum(rank, cost, out=rank)
    flat = np.ones(shape, dtype=bool)
    for i in range(q):
        f, r = np.moveaxis(flat, i, 0), np.moveaxis(rank, i, 0)
        f[:-1] &= r[1:] > r[:-1]
    layers = [np.flatnonzero(flat & (rank == j)) for j in range(9)]
    assert len(layers[0]) == len(layers[8]) == 1
    return cap, shape, layers

def gamma(data, sizes, width=4):
    cap, shape, layers = data
    # Z=(zeta^rev)^sgn, K=(chi^rev)^sgn. From the definitions,
    # H^{-1}=(x*I-K)/(x-1), Z*K=zeta^sgn. Thus B*H=Z,
    # where B_ab=(-1)^d(1+x+...+x^d). Solve its top column.
    H = np.zeros((int(np.prod(shape)), width), dtype=object)
    for j in range(9):
        d = 8-j
        if d < width:
            H[layers[j], d] = (-1)**d
    for j in range(8, 0, -1):
        U = np.zeros_like(H)
        U[layers[j]] = H[layers[j]]
        grid = U.reshape(shape + (width,))
        for i, N in enumerate(sizes):
            w = np.moveaxis(grid, i, 0)
            for a in range(cap):
                w[a] += w[cap]  # exactly one way to fill the whole class
                for b in range(a+1, cap):
                    w[a] += comb(N-a, b-a) * w[b]
        for k in range(j):
            d = j-k
            src = U[layers[k]]
            total = src.copy()
            for h in range(1, min(d+1, width)):
                total[:, h:] += src[:, :-h]
            H[layers[k]] += total if d % 2 else -total
    h = list(H[layers[0][0]])
    g = []
    for i in range(4):
        g.append(h[i] - sum(g[k]*comb(7-2*k, i-k) for k in range(i)))
    if width == 9:
        expected = [sum(g[k]*comb(7-2*k, i-k) for k in range(4)
                        if 0 <= i-k <= 7-2*k) for i in range(9)]
        assert h == expected
    return tuple(g)

def differences(seq):
    seq = list(seq)
    while seq:
        yield seq[0]
        seq = [b-a for a, b in zip(seq, seq[1:])]

u, v, s = sp.symbols("u v s")
def P(x):
    return sp.Poly(x, u, v, domain=sp.QQ)

def basis(z, degree):
    out = [P(1)]
    for i in range(degree):
        out.append(out[-1] * P((z-i)/(i+1)))
    return out

def interpolate(grid, degree):
    bu, bv = basis(u, degree), basis(v, degree)
    G = []
    for k in range(4):
        rows = [sum((c*p for c,p in zip(differences(a[k] for a in row), bv)), P(0))
                for row in grid]
        G.append(sum((p*c for p,c in zip(bu, differences(rows))), P(0)))
    return G

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def sizes(q, n, m):
    return (n,)*(q//2) + (m,)*(q//2)

for q, low in [(4,4), (8,3)]:
    data = flat_layers(q)
    print("classes", q, "flat types by rank", [len(a) for a in data[2]], flush=True)
    # Along a flag the partial choices in a class involve at most cap-1
    # elements before it becomes full. This bounds each group's degree.
    degree = (q//2)*(data[0]-1)
    grid = [[gamma(data, sizes(q, low+i, low+j)) for j in range(degree+1)]
            for i in range(degree+1)]
    G = interpolate(grid, degree)  # u=n-low, v=m-low
    D = disc(G)
    neg = sum(c < 0 for c in map(int, []))  # use exact rational signs below
    neg = len([c for c in D.coeffs() if c < 0])
    print("bivariate discriminant: bidegree", D.degree_list(),
          "nonzero coefficients", len(D.terms()), "negative coefficients", neg,
          "constant", D.eval({u:0,v:0}), flush=True)

    def specialize(p):
        return sp.Poly.from_dict(dict(p.terms()), (u,v), domain=sp.QQ).as_expr().subs(
            {u:s, v:(low+s)**2-low}, simultaneous=True).as_poly(s, domain=sp.QQ)

    gs = [specialize(p) for p in G]
    ds = disc(gs)
    signs = [1 if c > 0 else -1 for c in ds.all_coeffs() if c]
    variations = sum(a != b for a,b in zip(signs, signs[1:]))
    roots = [] if not variations else ds.intervals(inf=0, eps=sp.Rational(1,16))
    print("slice m=n^2, parameter s=n-low: gamma degrees", [p.degree() for p in gs],
          "gamma leading coefficients", [p.LC() for p in gs],
          "discriminant degree", ds.degree(), "Descartes variations", variations,
          "positive-axis isolating intervals", roots, flush=True)
    for n in (low, low+1, low+degree+2):
        actual = gamma(data, sizes(q,n,n*n), width=9)
        assert actual == tuple(p.eval(n-low) for p in gs)
        print("n", n, "gamma ascending", actual, "discriminant", disc(actual), flush=True)
    if roots:
        probes = {0}
        for (a,b), mult in roots:
            probes.update(range(max(0,int(sp.floor(a))-1), int(sp.ceiling(b))+2))
        for z in sorted(probes):
            if ds.eval(z) < 0:
                print("COUNTEREXAMPLE", q, "sizes", sizes(q,low+z,(low+z)**2),
                      "gamma", [p.eval(z) for p in gs], "disc", ds.eval(z), flush=True)
                break
```
