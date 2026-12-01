```python
from itertools import product
import numpy as np
import sympy as sp

triples = ("123", "456", "157", "247", "168", "348", "269", "359")

def petal(n, port, lines):
    dependent = {sum(1 << (int(i)-1) for i in line) for line in lines}
    p = 1 << (port-1)
    rank = [2 if a in dependent else min(3, a.bit_count()) for a in range(1 << n)]
    lifts = {}
    for a, r in enumerate(rank):
        if all(a & (1 << j) or rank[a | (1 << j)] > r for j in range(n)):
            b = a & ~p
            lifts[b] = lifts.get(b, 0) | (2 if a & p else 1)
    keys = sorted(lifts)
    z = np.array([[int(a & b == a) for a in keys] for b in keys], dtype=np.int64)
    return (np.array([lifts[a] for a in keys]), np.array([rank[a] for a in keys]),
            np.array([int(rank[a] == rank[a | p]) for a in keys]), z)

def gamma(petals):
    lift, rank, span, zeta = zip(*petals)
    def grid(v):
        return v[0][:, None, None], v[1][None, :, None], v[2][None, None, :]
    a, b, c = grid(lift)
    valid = (a & b & c) != 0
    ranks = np.where(valid, sum(grid(rank)) - np.maximum(0, sum(grid(span))-1), -1)
    assert np.count_nonzero(ranks == 7) == np.count_nonzero(ranks == 0) == 1

    def up(v):
        for i, z in enumerate(zeta):
            v = np.moveaxis(np.tensordot(z, v, axes=(1, i)), 0, i)
        return v

    f = [1] + [0]*63
    def flags(mask, last, cumulative):
        for j in range(last+1, 7):
            m = mask | (1 << (j-1))
            end = np.where(ranks == j, cumulative, 0)
            f[m] = int(end.sum())
            if j < 6:
                flags(m, j, up(end))
    flags(0, 0, np.ones_like(ranks))
    h = f.copy()
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                h[m] -= h[m ^ (1 << i)]
    assert min(h) >= 0
    g = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += h[63 ^ m]
    return sp.Matrix(g), f[1], f[63]

s, t = sp.symbols("s t")
for restore1, restore7 in product((False, True), repeat=2):
    A = petal(9, 1, triples + (("789",) if restore1 else ()))
    B = petal(9, 7, triples + (("789",) if restore7 else ()))
    print("restore at ports 1,7:", restore1, restore7, flush=True)
    samples = []
    for k in range(4, 8):
        g, atoms, maximal = gamma((A, B, petal(k, 1, ())))
        assert atoms == 15+k
        samples.append(g)
        print("s, gamma, maximal flags:", k, tuple(g), maximal, flush=True)
    a, b, c, check = samples
    d1, d2 = b-a, c-2*b+a
    pol = a + (s-4)*d1 + (s-4)*(s-5)*d2/2
    assert pol.subs(s, 7) == check
    print("Newton vectors:", tuple(a), tuple(d1), tuple(d2))
    G = sum(pol[i]*t**i for i in range(4))
    D = sp.Poly(sp.discriminant(G, t), s)
    print("discriminant degree, D(4), signs of coefficients of D(4+s):",
          D.degree(), D.eval(4), [sp.sign(q) for q in D.shift(4).all_coeffs()])
    intervals = D.intervals(eps=sp.Rational(1, 100000))
    print("all real discriminant roots (outward 0.001 bounds, multiplicity):",
          [(sp.floor(1000*l)/1000, sp.ceiling(1000*r)/1000, m)
           for (l, r), m in intervals], flush=True)
```
