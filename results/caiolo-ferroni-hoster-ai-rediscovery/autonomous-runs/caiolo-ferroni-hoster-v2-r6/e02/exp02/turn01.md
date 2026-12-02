```python
from itertools import count
from math import comb, prod
import numpy as np
import sympy as sp

y = sp.Symbol("y")
triples = ("123", "456", "157", "247", "168", "348", "269", "359")

def bitmask(s):
    return sum(1 << (int(c) - 1) for c in s)

def compute(tail, pappus):
    m = (1,) * 6 + tail
    shape = tuple(v + 1 for v in m)
    n, r = sum(m), sum(m) - 3
    lines = {bitmask(s) for s in triples + (("789",) if pappus else ())}
    assert all((u & v).bit_count() <= 1 for u in lines for v in lines if u != v)
    nr = [min(3, s.bit_count()) - int(s in lines) for s in range(512)]

    R = np.empty(shape, dtype=np.int16)
    support = np.empty(shape, dtype=np.int16)
    for a in np.ndindex(shape):
        s = sum(1 << i for i in range(9) if a[i] < m[i])
        support[a] = s
        R[a] = sum(a) - 3 + nr[s]

    flat_rank = np.full(shape, -1, dtype=np.int16)
    flat_count = 0
    for a in np.ndindex(shape):
        s = int(support[a])
        flat = all(R[a[:i] + (a[i] + 1,) + a[i+1:]] > R[a]
                   for i in range(9) if a[i] < m[i])
        assert flat == all(nr[s ^ (1 << i)] == nr[s]
                           for i in range(9) if m[i] - a[i] == 1)
        if flat:
            flat_rank[a] = R[a]
            flat_count += prod(comb(v, w) for v, w in zip(m, a))

    idx = [np.where(flat_rank == k) for k in range(r + 1)]
    assert len(idx[0][0]) == len(idx[r][0]) == 1
    F = np.zeros(shape + (r + 1,), dtype=object)
    F[(0,) * 10] = 1
    H = np.zeros(r + 1, dtype=object)
    xH = np.zeros(r + 1, dtype=object)

    for k in range(r + 1):
        z = np.zeros(shape + (k + 1,), dtype=object)
        z[idx[k]] = F[idx[k]][:, :k+1]
        # At b, sum F_a over contained rank-k flats, weighted by prod_i C(b_i,a_i).
        for i, size in enumerate(shape):
            v = np.moveaxis(z, i, 0)
            for b in range(size - 1, 0, -1):
                for a in range(b):
                    v[b] += comb(b, a) * v[a]

        for j in range(k + 1, r + 1):
            d = j - k
            term = (-1)**(d + 1) * z[idx[j]]
            out = F[idx[j]]
            for e in range(d + 1):
                out[:, e:e+k+1] += term
            F[idx[j]] = out

        d = r - k
        term = (-1)**d * z[m]
        H[d:d+k+1] += term
        xH[:k+1] += term

    assert H[r] == xH[0] == 0 and list(H[:r]) == list(xH[1:])
    h = list(map(int, H[:r]))
    assert h == h[::-1]
    # A spanning dual subset has independent primal complement.
    mu_abs = -sum((-1)**s.bit_count() * prod(m[i] for i in range(9) if s >> i & 1)
                  for s in range(512) if nr[s] == s.bit_count())
    assert h[0] == mu_abs

    rem = h.copy()
    gamma = []
    for i in range((r - 1)//2 + 1):
        g = rem[i]
        gamma.append(g)
        for j in range(r - 2*i):
            rem[i+j] -= g * comb(r - 1 - 2*i, j)
    assert not any(rem)
    G = sp.Poly.from_list(gamma[::-1], y, domain=sp.ZZ)
    Q = G.sqf_part().to_field()
    chain = Q.sturm()

    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    V = (variations([(-1)**p.degree() * p.LC() for p in chain]),
         variations([p.eval(0) for p in chain]),
         variations([p.LC() for p in chain]))
    name = "Pappus" if pappus else "non-Pappus"
    print(tail, name, "rank", r, "flats", flat_count, "G ascending", gamma,
          "sqfree degree", Q.degree(), "Sturm V(-inf,0,+inf)", V, flush=True)
    if V[0] - V[1] != Q.degree():
        print("DEFICIT: H ascending", h, flush=True)
    return G

def common_separators(polys):
    d = polys[0].degree()
    if any(p.degree() != d or p.sqf_part().degree() != d for p in polys):
        return "degree mismatch or repeated root"
    for bits in (16, 32, 64):
        boxes = [[iv for iv, mult in p.intervals(eps=sp.Rational(1, 2**bits))]
                 for p in polys]
        if any(len(row) != d for row in boxes):
            return "nonreal root"
        gaps = [(max(row[i][1] for row in boxes), min(row[i+1][0] for row in boxes))
                for i in range(d-1)]
        if all(lo < hi for lo, hi in gaps):
            cuts = []
            for lo, hi in gaps:
                for den in count(1):
                    q = sp.Rational(sp.floor(lo * den) + 1, den)
                    if q < hi:
                        cuts.append(q)
                        break
            signs = [[int(sp.sign(p.eval(q))) for q in cuts + [0]] for p in polys]
            assert all(row == [(-1)**(d-i-1) for i in range(d)] for row in signs)
            return cuts
        if any(max(row[i][0] for row in boxes) > min(row[i+1][1] for row in boxes)
               for i in range(d-1)):
            return "no common interlacer (strictly disjoint gap)"
    return "inconclusive at this isolation precision"

by_tail = {}
for tail in ((2, 2, 2), (2, 3, 4), (1, 2, 6), (4, 4, 4)):
    pair = [compute(tail, pappus) for pappus in (True, False)]
    by_tail[tail] = pair
    print(tail, "common gamma separators:", common_separators(pair), flush=True)
print("All four rank-12 cases, common gamma separators:",
      common_separators(by_tail[(2, 3, 4)] + by_tail[(1, 2, 6)]))
```
