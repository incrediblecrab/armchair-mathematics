```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod

import numpy as np
import sympy as sp

t = sp.symbols("t")
A, B, C, D = 3, 12, 48, 192
excluded = {A | B, A | C, A | D, B | C, B | D}
bases = [s for s in range(256) if s.bit_count() == 4 and s not in excluded]
vr = np.array([max((s & b).bit_count() for b in bases) for s in range(256)])
independent = [s for s in range(256) if vr[s] == s.bit_count()]

def canonical(m):
    p = [tuple(sorted(m[i:i+2])) for i in (0, 2, 4, 6)]
    return sum(sorted(p[:2]) + sorted(p[2:]), ())

binary = {canonical(m) for m in product((1, 2), repeat=8)}
long = set()
for n in (1, 2):
    for positions in combinations(range(8), n):
        for lengths in product((3, 5, 8), repeat=n):
            m = [1] * 8
            for i, length in zip(positions, lengths):
                m[i] = length
            long.add(canonical(m))
assert (len(binary), len(long), len(binary & long)) == (36, 39, 0)

def gamma(m):
    shape = tuple(v + 1 for v in m)
    d = np.indices(shape, dtype=np.int16).reshape(8, -1)
    support = sum((d[i] > 0).astype(np.int16) << i for i in range(8))
    q = d.sum(axis=0) - vr[support]
    cyclic = np.ones(len(q), dtype=bool)
    for i in range(8):
        cyclic &= (d[i] != 1) | (vr[support] == vr[support & ~(1 << i)])

    r = sum(m) - 4
    layers = [np.flatnonzero(cyclic & (q == k)) for k in range(r + 1)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [len(q)-1]

    # D[d] accumulates (1-x)U_d, initially (1-x)x^q(d).
    diff = np.zeros((len(q), r + 2), dtype=object)
    ix = np.flatnonzero(cyclic)
    diff[ix, q[ix]] = 1
    diff[ix, q[ix] + 1] = -1
    for k in range(r + 1):
        ids = layers[k]
        width = max(1, k)
        u = np.cumsum(diff[ids], axis=1)
        assert not np.any(u[:, width:])
        u = u[:, :width]
        assert np.array_equal(u, u[:, ::-1])
        if k == r:
            h = [(-1)**r * int(v) for v in u[0]]
            break

        # z[d] = sum over cyclic e<=d of corank k, weighted by prod C(d_i,e_i).
        z = np.zeros((len(q), width), dtype=object)
        z[ids] = u
        grid = z.reshape(shape + (width,))
        for i, cap in enumerate(m):
            a = grid.swapaxes(0, i)
            for j in range(cap, 0, -1):
                a[j] += a[0]
                for b in range(1, j):
                    a[j] += comb(j, b) * a[b]
        for j in range(k + 1, r + 1):
            targets = layers[j]
            contribution = z[targets]
            shift = j - k + 1
            diff[targets, :width] -= contribution
            diff[targets, shift:shift+width] += contribution

    # Independent constant-term check: |mu_M| = T_{M*}(0,1).
    mu_abs = sum((-1)**(4-s.bit_count()) *
                 prod(m[i] for i in range(8) if s & (1 << i))
                 for s in independent)
    assert h[0] == mu_abs > 0
    g = []
    for j in range((r-1)//2 + 1):
        c = h[j]
        g.append(c)
        for i in range(r - 2*j):
            h[j+i] -= c * comb(r-1-2*j, i)
    assert not any(h) and min(g) >= 0
    return tuple(g)

def variations(values):
    signs = [sp.sign(v) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

counts = Counter()
hits = []
print("m (AABBCCDD order) | Gamma constant first | square-free degree | V(-inf),V(0)")
for m in sorted(binary | long, key=lambda m: (sum(m), m)):
    g = gamma(m)
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    left = variations([f.LC() * (-1)**f.degree() for f in chain])
    zero = variations([f.eval(0) for f in chain])
    print("".join(map(str, m)), g, sf.degree(), (left, zero), flush=True)
    counts[(sum(m)-4, p.degree(), sf.degree(), left, zero)] += 1
    if left - zero < sf.degree():
        hits.append((m, g, sf.degree(), left, zero))
print("Counts by (rank, degree, square-free degree, V(-inf), V(0)):", sorted(counts.items()))
print("Deficits:", hits)
```
