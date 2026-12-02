```python
import base64
import itertools
import math
import random
from collections import Counter
from fractions import Fraction

import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the split F4 short-root module in characteristic 2.
# Coordinates of roots are doubled; the last two basis vectors are short coroots.
short = sorted(set(itertools.product((-1, 1), repeat=4)) |
               {tuple(s * (i == j) for i in range(4))
                for j in range(4) for s in (-2, 2)})
ix = {r: i for i, r in enumerate(short)}
I = tuple(1 << i for i in range(26))
roots = [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]

def add(a, b):
    return tuple(i + j for i, j in zip(a, b))

def neg(a):
    return tuple(-i for i in a)

def root_element(a):
    m = list(I)
    for i, b in enumerate(short):
        if b == neg(a):
            c4 = a[0]
            c3 = (3*c4 + sum(a[1:])) // 2
            m[i] ^= (1 << ix[a]) | ((c3 & 1) << 24) | ((c4 & 1) << 25)
        elif add(a, b) in ix:
            m[i] ^= 1 << ix[add(a, b)]
    if a in ix:
        for i, r in enumerate(roots[2:]):
            if (sum(j*k for j, k in zip(r, a)) // 2) % 2:
                m[24+i] ^= 1 << ix[a]
    return tuple(m)

def apply(m, v):
    z = 0
    while v:
        t = v & -v
        z ^= m[t.bit_length()-1]
        v -= t
    return z

def mul(a, b):
    return tuple(apply(a, v) for v in b)

x = list(map(root_element, roots))
w = [mul(mul(t, root_element(neg(r))), t) for t, r in zip(x, roots)]
r, s = roots[1:3]
u = [x[1], x[2], root_element(add(r, s)), root_element(add(add(r, s), s))]
swap = [u[1], u[0], u[3], u[2]]
pairs = [(I, I)]
seen = {I: I}
for m, image in pairs:
    for t, ti in zip(u, swap):
        k, ki = mul(m, t), mul(image, ti)
        if k not in seen:
            seen[k] = ki
            pairs.append((k, ki))
        else:
            assert seen[k] == ki
fixed = [k for k, ki in pairs if k == ki]
assert len(pairs) == 16 and len(fixed) == 4
u4 = next(k for k in fixed if mul(k, k) != I)
wb = mul(w[1], w[2])
# Relative rank-one generators of the Ree fixed-point group: the A1*A1
# orbit gives the diagonal A1, and the B2 orbit gives Sz(2).
full = [mul(x[0], x[3]), mul(w[0], w[3]), u4, mul(wb, wb)]
v0 = 1 << ix[(2, 0, 0, 0)]
vs, loc = [v0], {v0: 0}
for v in vs:
    for m in full:
        z = apply(m, v)
        if z not in loc:
            loc[z] = len(vs)
            vs.append(z)
    assert len(vs) <= 1755
assert len(vs) == 1755
P = [np.array([loc[apply(m, v)] for v in vs], dtype=np.int32) for m in full]
ident = np.arange(len(vs), dtype=np.int32)

def order(p):
    q = p
    for i in range(1, 65):
        if np.array_equal(q, ident):
            return i
        q = p[q]
    raise ArithmeticError("unexpected element order")

rng = random.Random(224)
simple = []
for target in (13, 5):
    while True:
        word = [rng.randrange(4) for _ in range(rng.randint(12, 45))]
        m = I
        for j in word:
            m = mul(m, full[j])
        m = mul(m, m)  # all squares belong to the simple derived subgroup
        p = np.array([loc[apply(m, v)] for v in vs], dtype=np.int32)
        if order(p) == target:
            simple.append(p)
            print("order", target, "matrix (26 little-endian uint32 columns):",
                  base64.b85encode(np.asarray(m, dtype="<u4").tobytes()).decode(),
                  flush=True)
            break
a, b = simple
G = PermutationGroup([Permutation(g.tolist()) for g in simple])
N = int(G.order())
assert N == 17971200
base = tuple(G.base)
print("simple group order", N, "base", base, "starting vector", v0, flush=True)

def orbit_mask(p, q):
    mask = np.zeros(len(p), dtype=bool)
    mask[0] = True
    while True:
        new = mask | mask[p] | mask[q]
        if np.array_equal(new, mask):
            return mask
        mask = new

def subgroup_order_through_base(p, q):
    pp, qq = p.tolist(), q.tolist()
    pts, seen = [base], {base}
    for t in pts:
        for g in (pp, qq):
            z = tuple(g[i] for i in t)
            if z not in seen:
                seen.add(z)
                pts.append(z)
        if len(pts) > 11232:
            return None
    return len(pts)

def count_on_cosets(mask, y, hsize):
    # A proper H-orbit is a subset stabilized by H. Verify its translates
    # have exactly [G:H] members, so its set stabilizer is precisely H.
    perms = [np.argsort(g) for g in (a, b, y)]
    masks = [mask]
    idx = {np.packbits(mask).tobytes(): 0}
    induced = [[], [], []]
    d = N // hsize
    for t in masks:
        for j, inv in enumerate(perms[:2]):
            z = t[inv]
            key = np.packbits(z).tobytes()
            if key not in idx:
                idx[key] = len(masks)
                masks.append(z)
            induced[j].append(idx[key])
        assert len(masks) <= d
    assert len(masks) == d
    induced[2] = [idx[np.packbits(t[perms[2]]).tobytes()] for t in masks]
    aa, yy = [np.asarray(induced[j], dtype=np.uint16) for j in (0, 2)]
    e = np.arange(d, dtype=np.uint16)
    todo, seen = [e.tobytes()], {e.tobytes()}
    hist = Counter()
    for key in todo:
        t = np.frombuffer(key, dtype=np.uint16)
        f = int(np.count_nonzero(t == e))
        assert f > 0
        hist[f] += 1
        for g in (aa, yy):
            z = g[t].tobytes()
            if z not in seen:
                seen.add(z)
                todo.append(z)
    assert len(seen) == hsize and hist[d] == 1
    D = N - d * sum(Fraction(n, f) for f, n in hist.items())
    assert D.denominator == 1
    print("degree", d, "|H|", hsize, "order-13 fixed cosets",
          np.count_nonzero(aa == e), "hist", sorted(hist.items()),
          "D", D, "delta", D/N, "D-threshold", D-4921344, flush=True)

found = set()
r = ident
for trial in range(1, 12001):
    for _ in range(rng.randint(5, 15)):
        r = simple[rng.randrange(2)][r]
    k = order(r)
    if k % 2:
        continue
    y = ident
    for _ in range(k//2):
        y = r[y]
    mask = orbit_mask(a, y)
    size = int(mask.sum())
    if not any(h % size == 0 for h in {7800, 11232} - found):
        continue
    hsize = subgroup_order_through_base(a, y)
    if hsize in {7800, 11232} - found:
        print("trial", trial, "subgroup order", hsize, "subset size", size,
              flush=True)
        count_on_cosets(mask, y, hsize)
        found.add(hsize)
        if len(found) == 2:
            break
print("stabilizer orders completed:", sorted(found))
```
