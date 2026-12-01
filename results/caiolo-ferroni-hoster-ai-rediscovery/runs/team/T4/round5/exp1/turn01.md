```python
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

x = sp.symbols("x")

def flat_mask(rank, masks, n):
    flat = np.ones(len(masks), dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rank[masks | bit] > rank)
    return flat

def sturm_certificate(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (p.degree(),
            variations([(-1)**f.degree() * f.LC() for f in seq]),
            variations([f.eval(0) for f in seq]),
            variations([f.LC() for f in seq]))

def compute(k, variant):
    n = 15 + k
    r = n - 4
    masks = np.arange(1 << n, dtype=np.int32)
    size = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int16)
    forbidden = [(7,), (), (7,)] if variant == "A" else [(), (7, 25), ()]
    rn = size[masks >> 15].copy()
    offset = 0
    for b, excluded in zip((4, 5, 6), forbidden):
        local = np.minimum(size[:1 << b], 3).copy()
        for triple in excluded:
            local[triple] = 2
        rn += local[(masks >> offset) & ((1 << b) - 1)]
        offset += b
    rn = np.minimum(rn, 4)
    rm = size - 4 + rn[::-1]
    fn = flat_mask(rn, masks, n)
    fm = flat_mask(rm, masks, n)
    layers = [masks[fn & (rn == j)] for j in (2, 3)]
    hist = [dict(sorted(Counter(map(int, size[layer])).items())) for layer in layers]
    lines = layers[0][size[layers[0]] == 3]
    planes = layers[1][size[layers[1]] == 6]
    incidence = int(np.sum((planes[:, None] & lines) == lines))
    rank_size = np.bincount((n + 1) * rn + size, minlength=5 * (n + 1))

    # Each class permits all internal permutations. Keep its subset cardinality;
    # the binomial transform counts every labeled subflat of a representative.
    classes = ([3, 1, 5, 3, 3] if variant == "A" else [4, 1, 2, 2, 6])
    if k:
        classes.append(k)
    dims = tuple(c + 1 for c in classes)
    ids = np.zeros_like(masks)
    offset = 0
    transforms = []
    for c in classes:
        ids = ids * (c + 1) + size[(masks >> offset) & ((1 << c) - 1)]
        offset += c
        transforms.append(np.array([[comb(i, j) if j <= i else 0
                                      for j in range(c + 1)] for i in range(c + 1)],
                                    dtype=object))
    rep = np.zeros(int(np.prod(dims)), dtype=np.int32)
    rep[ids] = masks
    ranks, flat = rm[rep], fm[rep]
    assert np.array_equal(ranks[ids], rm) and np.array_equal(flat[ids], fm)
    assert fm[0] and fm[-1] and rm[-1] == r
    by_rank = [flat & (ranks == q) for q in range(r + 1)]

    F = np.zeros((len(rep), r + 1), dtype=object)
    F[0, 0] = 1
    totals = []
    for q in range(r + 1):
        layer = np.zeros((len(rep), q + 1), dtype=object)
        layer[by_rank[q]] = F[by_rank[q], :q + 1]
        z = layer.reshape(dims + (q + 1,))
        for axis, T in enumerate(transforms):
            z = np.moveaxis(np.tensordot(T, z, axes=([1], [axis])), 0, axis)
        z = z.reshape(-1, q + 1)
        totals.append(list(map(int, z[-1])))
        for p in range(q + 1, r + 1):
            gap = p - q
            below = z[by_rank[p]]
            add = np.zeros((len(below), p + 1), dtype=object)
            for shift in range(gap + 1):
                add[:, shift:shift + q + 1] += below
            F[by_rank[p], :p + 1] += (-1)**(gap + 1) * add

    h, xh = [0] * (r + 1), [0] * (r + 1)
    for q, total in enumerate(totals):
        gap = r - q
        for j, a in enumerate(total):
            h[gap + j] += (-1)**gap * a
            xh[j] += (-1)**gap * a
    assert h.pop() == 0 and [0] + h == xh and h == h[::-1]
    spanning = size[rm == r]
    assert h[0] == (-1)**r * int(np.where(spanning % 2, -1, 1).sum())
    D = r - 1
    rem, g = h.copy(), []
    for j in range(D // 2 + 1):
        a = rem[j]
        g.append(a)
        for i in range(D - 2*j + 1):
            rem[j + i] -= a * comb(D - 2*j, i)
    assert not any(rem)
    print("k,variant =", k, variant, "N line/plane hist =", hist,
          "3-line/6-plane incidences =", incidence, "M flats =", int(fm.sum()))
    print("H ascending =", h)
    print("G ascending =", g)
    print("H Sturm (sqf degree, V(-inf), V(0), V(+inf)) =", sturm_certificate(h),
          flush=True)
    return hist, rank_size, h, g

def evaluate(coefs, t):
    value = 0
    for a in reversed(coefs):
        value = value * t + a
    return value

for k in range(3):
    A, B = (compute(k, v) for v in "AB")
    assert A[0] == B[0]
    print("N rank-size distributions equal:", np.array_equal(A[1], B[1]))
    print("Delta G (A-B) =", [a - b for a, b in zip(A[3], B[3])])
    print("H(1) A/B =", Fraction(sum(A[2]), sum(B[2])))
    d = len(A[3]) - 1
    cuts = []
    for exponent in range(- forty if False else -40, 20):
        t = -Fraction(2)**exponent
        sign = (-1)**(len(cuts) + 1)
        if all(sign * evaluate(poly, t) > 0 for poly in (A[3], B[3])):
            cuts.append(t)
        if len(cuts) == d - 1:
            break
    print("Common alternating gamma cuts from 0 toward -inf =", list(map(str, cuts)),
          "full separation =", len(cuts) == d - 1 and
          all(poly[0] > 0 and poly[-1] > 0 for poly in (A[3], B[3])), flush=True)
```
