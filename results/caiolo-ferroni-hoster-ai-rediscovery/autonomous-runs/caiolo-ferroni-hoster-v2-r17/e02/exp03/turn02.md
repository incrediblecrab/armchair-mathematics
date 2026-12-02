```python
from itertools import product, combinations
from collections import Counter
from math import comb, prod
import numpy as np
import sympy as sp

def canon(m):
    p = [tuple(sorted(m[i:i+2])) for i in (0, 2, 4, 6)]
    return sum(sorted(p[:2]) + sorted(p[2:]), ())

binary = {canon(m) for m in product((1, 2), repeat=8)}
long = set()
for n in (1, 2):
    for pos in combinations(range(8), n):
        for lengths in product((3, 5, 8), repeat=n):
            m = [1]*8
            for i, a in zip(pos, lengths):
                m[i] = a
            long.add(canon(m))
cases = binary | long
assert (len(binary), len(long), len(cases)) == (36, 39, 75)

def le(m, b):
    return all(x <= y for x, y in zip(m, b))

boxes = sorted(b for b in cases if not any(b != c and le(b, c) for c in cases))
assert len(boxes) == 6
print("Representatives:", len(cases), "maximal computation boxes:", boxes, flush=True)

A, B, C, D = 3, 12, 48, 192
excluded = {A|B, A|C, A|D, B|C, B|D}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in excluded]
vr = np.array([max((b&s).bit_count() for b in bases) for s in range(256)])
indep = [s for s in range(256) if vr[s] == s.bit_count()]

def compute_box(box, wanted):
    # For complement counts d, the upper interval is the flat lattice
    # of the dual of the restriction to those d remaining primal copies.
    shape = tuple(v+1 for v in box)
    d = np.indices(shape, dtype=np.int16).reshape(8, -1)
    support = sum((d[i] > 0).astype(np.int16) << i for i in range(8))
    q = d.sum(axis=0) - vr[support]
    cyclic = np.ones(len(q), dtype=bool)
    for i in range(8):
        cyclic &= (d[i] != 1) | (vr[support] == vr[support & ~(1 << i)])
    r = sum(box) - 4
    layers = [np.flatnonzero(cyclic & (q == k)) for k in range(r+1)]
    assert layers[0].tolist() == [0]
    targets = {int(np.ravel_multi_index(m, shape)): m for m in wanted}
    result = {}

    # Accumulate (1-x) U_d.  Each smaller cyclic e contributes
    # -prod C(d_i,e_i) (1-x^(q(d)-q(e)+1)) U_e.
    diff = np.zeros((len(q), r+2), dtype=object)
    ix = np.flatnonzero(cyclic)
    diff[ix, q[ix]] = 1
    diff[ix, q[ix]+1] = -1
    for k, ids in enumerate(layers):
        width = max(1, k)
        u = np.cumsum(diff[ids], axis=1)
        assert not np.any(u[:, width:])
        u = u[:, :width]
        assert np.array_equal(u, u[:, ::-1])
        for row, idx in enumerate(ids):
            if idx not in targets:
                continue
            m = targets[idx]
            h = [(-1)**k * int(a) for a in u[row]]
            # Independent check: |mu_M| = T_{M*}(0,1).
            assert h[0] == sum((-1)**(4-s.bit_count()) *
                prod(m[i] for i in range(8) if s >> i & 1) for s in indep)
            g = []
            for j in range((k-1)//2+1):
                c = h[j]
                g.append(c)
                for a in range(k-2*j):
                    h[j+a] -= c * comb(k-1-2*j, a)
            assert not any(h) and g[0] > 0 and min(g) >= 0
            result[m] = tuple(g)
        if k == r:
            break

        z = np.zeros((len(q), width), dtype=object)
        z[ids] = u
        grid = z.reshape(shape + (width,))
        for i, cap in enumerate(box):
            a = grid.swapaxes(0, i)
            for j in range(cap, 0, -1):
                for b in range(j):
                    a[j] += comb(j, b) * a[b]
        for j in range(k+1, r+1):
            dest = layers[j]
            shift = j-k+1
            v = z[dest]
            diff[dest, :width] -= v
            diff[dest, shift:shift+width] += v
    assert set(result) == wanted
    return result

results = {}
for b in boxes:
    here = {m for m in cases if le(m, b)}
    part = compute_box(b, here)
    assert all(results[m] == part[m] for m in part.keys() & results.keys())
    results.update(part)
assert set(results) == cases and results[(1,)*8] == (30, 150)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

t = sp.symbols("t")
summary, hits = Counter(), []
print("m | gamma (constant first) | sqf degree | V(-inf),V(0)")
for m in sorted(cases, key=lambda a: (sum(a), a)):
    g = results[m]
    p = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    left = variations([f.LC()*(-1)**f.degree() for f in chain])
    zero = variations([f.eval(0) for f in chain])
    print("".join(map(str, m)), g, sf.degree(), (left, zero))
    summary[(sum(m)-4, p.degree(), sf.degree(), left, zero)] += 1
    if left-zero != sf.degree():
        hits.append((m, g, sf.degree(), left, zero))
print("Counts (rank, degree, sqf degree, V(-inf), V(0)):", sorted(summary.items()))
print("Deficits:", hits)
```
