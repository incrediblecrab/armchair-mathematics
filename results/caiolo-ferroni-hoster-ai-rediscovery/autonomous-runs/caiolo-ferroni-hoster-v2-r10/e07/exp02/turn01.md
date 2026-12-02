```python
from itertools import product, combinations
from math import comb, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
def mask(s):
    return sum(1 << (int(i) - 1) for i in s)

lines = {mask(s) for s in ("123", "456", "157", "247", "168", "348", "269", "359")}

def compute(abc, dependent):
    m = (1,) * 6 + abc
    shape = tuple(v + 1 for v in m)
    N, R = prod(shape), sum(m) - 3
    dep = lines | ({mask("789")} if dependent else set())
    base = np.array([2 if s in dep else min(3, s.bit_count()) for s in range(512)])
    k = np.indices(shape, dtype=np.int16)
    support = sum((k[i] < m[i]).astype(np.int16) << i for i in range(9))
    rank = k.sum(axis=0) - 3 + base[support]
    flat = np.ones(shape, dtype=bool)
    for i in range(9):
        inc = np.diff(rank, axis=i)
        assert np.all((inc == 0) | (inc == 1))
        np.moveaxis(flat, i, 0)[:-1] &= np.moveaxis(inc, i, 0) == 1
    ids = [np.flatnonzero(flat & (rank == j)) for j in range(R + 1)]
    assert ids[0].tolist() == [0] and ids[R].tolist() == [N - 1]

    # (Z-xX)H*=(1-x)X. Start each row at (-x)^corank,
    # then subtract (-1)^d [d+1]_x times its upper-flat sums.
    H = np.zeros((N, R + 1), dtype=object)
    for j, rows in enumerate(ids):
        H[rows, R-j] = (-1)**(R-j)
    for j in range(R, 0, -1):
        w = R-j+1
        z = np.zeros(shape + (w,), dtype=object)
        upper = z.reshape(N, w)
        upper[ids[j]] = H[ids[j], :w]
        # Product binomial transform: sum over actual rank-j supersets
        # of a fixed representative, not merely over comparable types.
        for axis, M in enumerate(m):
            v = np.moveaxis(z, axis, 0)
            for a in range(M):
                for b in range(a+1, M+1):
                    v[a] += comb(M-a, b-a) * v[b]
        for i in range(j):
            d = j-i
            rows = ids[i]
            term = upper[rows]
            if d % 2 == 0:
                term = -term
            h = H[rows, :R-i+1]
            for t in range(d+1):
                h[:, t:t+w] += term
            H[rows, :R-i+1] = h

    assert H[0, R] == 0
    coeff = tuple(map(int, H[0, :R]))
    assert coeff == coeff[::-1] and min(coeff) > 0
    # Independent constant-term check: complements of dual spanning
    # subsets are precisely the independent primal subsets.
    mu_abs = -sum((-1)**len(I) * prod(m[i] for i in I)
                  for n in range(4) for I in combinations(range(9), n)
                  if sum(1 << i for i in I) not in dep)
    assert coeff[0] == mu_abs

    d = R-1
    rem = list(coeff)
    gamma = []
    for i in range(d//2 + 1):
        g = rem[i]
        gamma.append(g)
        for t in range(d-2*i+1):
            rem[i+t] -= g * comb(d-2*i, t)
    assert not any(rem)
    return coeff, tuple(gamma)

def sturm(coeff):
    H = sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.ZZ)
    P = H.sqf_part()
    seq = [P, P.diff()]
    while seq[-1].degree() > 0:
        a, b = seq[-2:]
        # Positive-leading divisor makes pseudo-remainder a positive
        # multiple of the rational remainder, preserving Sturm signs.
        c = -a.prem(b if b.LC() > 0 else -b)
        assert not c.is_zero
        seq.append(c.primitive()[1])
    def variations(vals):
        s = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(a != b for a, b in zip(s, s[1:]))
    return (P.degree(),
            variations([(-1)**p.degree() * p.LC() for p in seq]),
            variations([p.eval(0) for p in seq]),
            variations([p.LC() for p in seq]))

seen = {}
n = 0
for abc in product((1, 2, 4), repeat=3):
    key = tuple(sorted(abc))
    pair = []
    for name, dependent in (("Pappus", True), ("non-Pappus", False)):
        h, g = compute(abc, dependent)
        cert = sturm(h)
        pair.append((h, g, cert))
        n += 1
        if cert[1] - cert[3] < cert[0] or cert[2] != cert[3]:
            print("WITNESS", abc, name, "ascending H*", h,
                  "(sqf degree,V-,V0,V+)", cert, flush=True)
    assert pair[1][0][0] - pair[0][0][0] == prod(abc)
    if key in seen:
        assert seen[key] == pair
    else:
        seen[key] = pair
        print("sizes", key, "(sqf degree,V-,V0,V+) and ascending gamma:", flush=True)
        for name, (h, g, cert) in zip(("Pappus", "non-Pappus"), pair):
            print(name, cert, g, flush=True)
            if key == (1, 1, 1):
                print("ascending H*", h, flush=True)
print("completed", n, "ordered matroids;", len(seen), "matched permutation classes")
```
