```python
from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

t = sp.symbols("t")

def independent(columns, I):
    pivots = [None] * 4
    for i in I:
        v = list(columns[i])
        for j in range(4):
            if v[j] == 0:
                continue
            if pivots[j] is None:
                inv = pow(v[j], -1, 11)
                pivots[j] = [(z * inv) % 11 for z in v]
                break
            c = v[j]
            v = [(z - c*w) % 11 for z, w in zip(v, pivots[j])]
        else:
            return False
    return True

def grid(a, b, punctures):
    deleted = {(0, 0), (1, 1), (2, 2)} if punctures == 3 else {(0, 0), (1, 1)}
    labels = [(i, j) for i in range(4) for j in range(4) if (i, j) not in deleted]
    rows = [(0, 1), (1, 0), (1, 1), (1, a)]
    cols = [(0, 1), (1, 0), (1, 1), (1, b)]
    columns = [tuple(u*v % 11 for u in rows[i] for v in cols[j]) for i, j in labels]
    n = len(columns)
    N = 1 << n
    masks = np.arange(N)
    size = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
    primal = np.zeros(N, dtype=np.int16)
    for k in range(1, 5):
        for I in combinations(range(n), k):
            if independent(columns, I):
                primal[sum(1 << i for i in I)] = k
    for i in range(n):
        p = primal.reshape(-1, 2, 1 << i)
        np.maximum(p[:, 0], p[:, 1], out=p[:, 1])
    assert primal[-1] == 4
    graphs = sum(
        int(primal[sum(1 << k for k in I)] == 3)
        for I in combinations(range(n), 4)
        if len({labels[k][0] for k in I}) == len({labels[k][1] for k in I}) == 4
    )

    dual = size - 4 + primal[::-1]
    r = int(dual[-1])
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        f = flat.reshape(-1, 2, 1 << i)
        z = dual.reshape(-1, 2, 1 << i)
        f[:, 0] &= z[:, 1] > z[:, 0]
    levels = [masks[flat & (dual == j)] for j in range(r + 1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [N - 1]

    # upper[j][F] sums h_T over all rank-j flats T containing F.
    upper, bounds = {}, {}
    for i in range(r, -1, -1):
        ids = levels[i]
        if i == r:
            h = np.ones((1, 1), dtype=np.int64)
        else:
            # Bounds every intermediate coefficient, including supersets sums.
            assert 1 + sum((j-i+1)*bounds[j] for j in range(i+1, r+1)) < 2**63
            v = np.zeros((len(ids), r-i+1), dtype=np.int64)
            v[:, r-i] = (-1)**(r-i)
            for j in range(i+1, r+1):
                summand = (-1)**(j-i+1) * upper[j][ids]
                w = summand.shape[1]
                for shift in range(j-i+1):
                    v[:, shift:shift+w] += summand
            assert np.all(v[:, -1] == 0)
            h = v[:, :-1]
            assert np.array_equal(h, h[:, ::-1]) and np.all(h >= 0)
        if i:
            bounds[i] = len(ids) * int(h.max())
            assert bounds[i] < 2**63
            s = np.zeros((N, h.shape[1]), dtype=np.int64)
            s[ids] = h
            for bit in range(n):
                p = s.reshape(-1, 2, 1 << bit, h.shape[1])
                p[:, 0] += p[:, 1]
            upper[i] = s

    H = list(map(int, h[0]))
    mu = sum((-1)**k.bit_count() for k in range(N) if dual[k] == r)
    assert H[0] == (-1)**r * mu
    d = r - 1
    rem = H.copy()
    gamma = []
    for i in range(d//2 + 1):
        c = rem[i]
        gamma.append(c)
        for j in range(d-2*i+1):
            rem[i+j] -= c * comb(d-2*i, j)
    assert not any(rem)
    return graphs, len(levels[-2]), tuple(gamma)

def cert(g):
    G = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = G.exquo(G.gcd(G.diff()))
    chain = Q.sturm()
    def variations(signs):
        s = [x for x in signs if x]
        return sum(a != b for a, b in zip(s, s[1:]))
    left = variations([sp.sign(p.LC()) * (-1)**p.degree() for p in chain])
    right = variations([sp.sign(p.eval(0)) for p in chain])
    return Q.degree(), left, right

def mesh(polys):
    candidates = sorted({Fraction(0)} | {
        -Fraction(2)**e * m for e in range(-18, 8) for m in (1, 3, 5)
    }, reverse=True)
    chosen = []
    for x in candidates:
        vals = [sum(c*x**i for i, c in enumerate(g)) for g in polys]
        if all(v * (-1)**len(chosen) > 0 for v in vals):
            chosen.append(x)
            if len(chosen) == 5:
                break
    return list(map(str, chosen))

for punctures in (2, 3):
    results = {(a,b): grid(a,b,punctures) for a in (2,3) for b in range(2,11)}
    print("punctures", punctures, "graph counts in b=2,...,10 order")
    for a in (2,3):
        print("a =", a, [results[a,b][0] for b in range(2,11)])
    print("graphs | dual coatoms | Gamma ascending | (deg Q,V(-inf),V(0)) | cases")
    for row in sorted(set(results.values())):
        print(*row, cert(row[2]), list(results.values()).count(row), sep=" | ")
    first, second = results[2,2], results[2,3]
    print("(2,3) minus (2,2): coatoms", second[1]-first[1],
          "Gamma", tuple(y-x for x,y in zip(first[2], second[2])))
    print("common alternating-sign arguments starting at 0:",
          mesh({row[2] for row in results.values()}), flush=True)
```
