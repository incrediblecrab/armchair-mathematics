```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb, prod
import numpy as np
import sympy as sp

z = sp.Symbol("z")
edges = list(combinations(range(4), 2))  # AB, AC, AD, BC, BD, CD
unions = [(3 << (2*i)) | (3 << (2*j)) for i, j in edges]

@lru_cache(None)
def grid(m):
    y = np.indices(tuple(v+1 for v in m), dtype=np.int16)
    support = sum((y[i] > 0).astype(np.int16) << i for i in range(8))
    return y, support, y.sum(axis=0)

def gamma(m, graph):
    y, support, size = grid(m)
    excluded = {u for i, u in enumerate(unions) if graph >> i & 1}
    d = np.array([min(4, s.bit_count()) - int(s in excluded)
                  for s in range(256)], dtype=np.int16)
    corank = size - d[support]
    flat = np.ones(support.shape, dtype=bool)
    for i in range(8):
        flat &= (y[i] != 1) | (d[support ^ (1 << i)] == d[support])

    r = sum(m) - 4
    idx = [np.flatnonzero(flat & (corank == k)) for k in range(r+1)]
    assert idx[0].tolist() == [0] and idx[r].tolist() == [support.size-1]

    # Solve Q H* = R, retaining ordinary polynomial coefficients as Python ints.
    vals = [np.zeros((len(I), k+1), dtype=object) for k, I in enumerate(idx)]
    for k in range(r+1):
        vals[k][:, k] = (-1)**k
    for k in range(r):
        if k:
            assert not np.any(vals[k][:, k])
        w = max(1, k)
        t = np.zeros(support.shape + (w,), dtype=object)
        rows = t.reshape(-1, w)
        rows[idx[k]] = vals[k][:, :w]
        # At y, sum H*(z) over corank-k suboccupancies z <= y,
        # with multiplicity product_i binom(y_i,z_i).
        for axis, cap in enumerate(m):
            a = np.moveaxis(t, axis, 0)
            for j in range(cap, 0, -1):
                for i in range(j):
                    b = comb(j, i)
                    a[j] += a[i] if b == 1 else b*a[i]
        for ell in range(k+1, r+1):
            delta = ell-k
            v = rows[idx[ell]]
            if delta % 2 == 0:
                v = -v
            for shift in range(delta+1):
                vals[ell][:, shift:shift+w] += v

    h = list(map(int, vals[r][0]))
    assert h.pop() == 0 and h == h[::-1]
    D = r-1
    g = []
    rem = h.copy()
    for j in range(D//2+1):
        g.append(rem[j])
        for i in range(D-2*j+1):
            rem[j+i] -= g[j]*comb(D-2*j, i)
    assert not any(rem)
    # Independent constant check: T_N(0,1), via independent sets of N.
    constant = sum((-1)**(4-s.bit_count()) *
                   prod(m[i] for i in range(8) if s >> i & 1)
                   for s in range(256) if s.bit_count() <= 4 and s not in excluded)
    assert g[0] == constant
    return tuple(g)

@lru_cache(None)
def certify(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    F = P.sqf_part()
    chain = F.sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([p.LC()*(-1)**p.degree() for p in chain])
    v0 = variations([p.eval(0) for p in chain])
    vp = variations([p.LC() for p in chain])
    intervals = [ab for ab, mult in F.intervals(eps=sp.Rational(1, 10**8))]
    return (P.degree(), F.degree(), vm, v0, vp), intervals

def summarize(name, cases):
    counts = Counter()
    bounds = []
    for label, g in cases.items():
        cert, intervals = certify(g)
        deg, sqdeg, vm, v0, vp = cert
        counts[cert] += 1
        if vm-v0 != sqdeg:
            print("DEFICIT", name, label, "ascending gamma", g, "Sturm", cert)
        if deg == sqdeg == vm-v0:
            bounds.append(intervals)
    print(name, "distinct gamma:", len(set(cases.values())),
          "(degree,sqfree degree,V(-inf),V(0),V(+inf)):", dict(counts))
    if len(bounds) != len(cases):
        return
    cuts = []
    for j in range(len(bounds[0])-1):
        lo, hi = max(b[j][1] for b in bounds), min(b[j+1][0] for b in bounds)
        if lo >= hi:
            print("No certified common gap after root", j+1)
            return
        for q in range(1, 100000):
            p = sp.ceiling(q*hi)-1
            if q*lo < p:
                cuts.append(sp.Rational(p, q))
                break
        else:
            cuts.append((lo+hi)/2)
    signs = set()
    for g in cases.values():
        signs.add(tuple([(-1)**(len(g)-1)*sp.sign(g[-1])] +
                        [sp.sign(sum(c*t**i for i,c in enumerate(g))) for t in cuts] +
                        [sp.sign(g[0])]))
    print("common cuts, increasing:", cuts, "signs including -inf and 0:", signs)

vamos = {}
for heavy in (0, 2):
    for a in range(1, 6):
        m = [1]*8
        m[2*heavy:2*heavy+2] = [a, 10-a]
        key = ("AC"[heavy//2], a)
        vamos[key] = gamma(tuple(m), 31)
        print("Vamos", key, vamos[key], flush=True)
assert vamos["A", 5][0] == 278 and vamos["C", 5][0] == 302
summarize("Vamos splits", vamos)

m = (5,4,2,1,2,1,1,1)
graphs = {mask: gamma(m, mask) for mask in range(64)}
summarize("64 graphs", graphs)
base = graphs[0]
diff = [tuple(a-b for a,b in zip(graphs[1 << j], base)) for j in range(6)]
affine = all(g == tuple(b + sum(diff[j][i] for j in range(6) if mask >> j & 1)
                        for i,b in enumerate(base)) for mask,g in graphs.items())
print("empty graph:", base, "complete graph:", graphs[63])
print("exactly additive in six edge indicators:", affine)
if affine:
    for edge, row in zip(("AB","AC","AD","BC","BD","CD"), diff):
        print(edge, row)
```
