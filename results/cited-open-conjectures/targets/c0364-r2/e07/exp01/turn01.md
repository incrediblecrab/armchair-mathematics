```python
import ctypes.util
import importlib.util
import itertools
import math
import os
import shutil
import tempfile
from functools import lru_cache

import numpy as np
import sympy as sp

print("exact backends:",
      {m: importlib.util.find_spec(m) is not None
       for m in ("islpy", "z3", "ppl", "PyNormaliz")},
      {m: ctypes.util.find_library(m) for m in ("isl", "z3")},
      {m: shutil.which(m) for m in ("isl", "z3", "Normaliz")}, flush=True)

def hive(n):
    v = [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]
    ix = {p: k for k, p in enumerate(v)}
    rows, tags = [], []
    for i in range(n - 1):
        for j in range(n - 1 - i):
            a, b, c = (i, j), (i + 1, j), (i, j + 1)
            d, e, f = (i + 1, j + 1), (i + 2, j), (i, j + 2)
            for k, (p, q, r, s) in enumerate(((b, c, a, d), (b, d, c, e), (c, d, b, f))):
                row = [0] * len(v)
                for pt, sign in ((p, 1), (q, 1), (r, -1), (s, -1)):
                    row[ix[pt]] += sign
                rows.append(row)
                tags.append((i, j, k))
    interior = [k for k, (i, j) in enumerate(v) if i and j and i + j < n]
    return v, np.array(rows, dtype=int), tags, interior

v4, F4, tags4, int4 = hive(4)
v8, F8, tags8, int8 = hive(8)
A = F4[:, int4]

# Lift an integral rank-four anchor to the doubled boundary by subdividing
# its triangles. The fine rhombus slacks are zero or an original slack.
T = np.zeros((len(v8), len(v4)), dtype=int)
for k, (i, j) in enumerate(v8):
    a, b = i // 2, j // 2
    if i % 2 and j % 2:
        pts = [(a + 1, b), (a, b + 1)]
    else:
        pts = [(a, b), (a + i % 2, b + j % 2)]
    for p in pts:
        T[k, v4.index(p)] += 1
rows4 = {tuple(row): k for k, row in enumerate(F4)}
lift = np.array([rows4[tuple(row)] if row.any() else -1 for row in F8 @ T])
assert np.all(np.bincount(lift[lift >= 0], minlength=18) == 2)

# Equal adjacent boundary slopes force both rhombi in the interlacing
# squeeze to be flat. Parametrize all integral fixed-boundary differences.
forced = [t for t, (i, j, k) in enumerate(tags8)
          if (j == 0 and i % 2 == 0 and k in (0, 1))
          or (i == 0 and j % 2 == 0 and k in (0, 2))
          or (i + j == 6 and j % 2 == 0 and k in (1, 2))]
assert np.all(lift[forced] == -1)
N = sp.Matrix(F8[np.ix_(forced, int8)]).nullspace()
K = sp.Matrix.hstack(*N)
assert all(x.is_Integer for x in K)
# SymPy takes the free coordinates themselves as the nullspace parameters.
assert all(any(list(K.row(i)) == list(sp.eye(K.cols).row(j))
               for i in range(K.rows)) for j in range(K.cols))
B = F8[:, int8] @ np.array(K, dtype=int)
print("fixed-boundary coordinates, base/doubled:", A.shape[1], B.shape[1], flush=True)

# Exact fixed-boundary rank-four moves. In each sign chamber of A*x,
# extreme primitive rays are normalized cross products of two rows.
# A conformally indecomposable move is a primitive ray or lies in a
# parallelepiped of three such rays (subtract a ray if its coefficient >=1).
rays = set()
for p, q in itertools.combinations(A, 2):
    v = np.cross(p, q)
    g = math.gcd(*map(int, v))
    if g:
        rays.add(tuple(v // g))
radius = 3 * max(max(map(abs, r)) for r in rays)
points = np.array(list(itertools.product(range(-radius, radius + 1), repeat=3)))
images = points @ A.T
G, AG = [], []
for k in np.argsort(np.abs(images).sum(axis=1), kind="stable"):
    y = images[k]
    if not y.any():
        continue
    lo, hi = np.minimum(y, 0), np.maximum(y, 0)
    if AG and np.any(np.all((ag >= lo) & (ag <= hi), axis=1)):
        continue
    G.append(tuple(map(int, points[k])))
    AG.append(y)
    ag = np.array(AG)
assert set(G) == {tuple(-x for x in p) for p in G}
print("move search radius / conformally indecomposable moves:", radius, len(G), flush=True)

# A fiber with >=j points contains a connected j-point cluster through
# ANY chosen anchor: conformal decomposition connects every point to it.
# Project each such cluster to its componentwise minimum required slacks.
w = 3 * int(np.abs(ag).max())
@lru_cache(None)
def need(p):
    u = np.maximum(0, -(A @ np.array(p)))
    assert np.all(u <= w)
    return sum(((1 << int(x)) - 1) << (j * w) for j, x in enumerate(u))

@lru_cache(None)
def neighbors(p):
    return tuple(tuple(x + y for x, y in zip(p, g)) for g in G)

def minimal(masks):
    accepted, post = [], [0] * (18 * w)
    for m in sorted(masks, key=lambda x: (x.bit_count(), x)):
        candidates = (1 << len(accepted)) - 1
        omit = ((1 << (18 * w)) - 1) ^ m
        while candidates and omit:
            bit = omit & -omit
            candidates &= ~post[bit.bit_length() - 1]
            omit ^= bit
        if candidates:
            continue
        idx = 1 << len(accepted)
        accepted.append(m)
        bits = m
        while bits:
            bit = bits & -bits
            post[bit.bit_length() - 1] |= idx
            bits ^= bit
    return np.array([[(m >> (j*w) & ((1 << w)-1)).bit_count()
                      for j in range(18)] for m in accepted], dtype=np.int16)

levels = {}
states = {((0, 0, 0),): 0}
for size in (2, 3, 4):
    masks, nxt = set(), {}
    for pts, mask in states.items():
        for p in pts:
            for q in neighbors(p):
                if q in pts:
                    continue
                m = mask | need(q)
                masks.add(m)
                if size < 4:
                    nxt[tuple(sorted((*pts, q)))] = m
    levels[size] = minimal(masks)
    print("cluster size / distinct requirements / minimal requirements:",
          size, len(masks), len(levels[size]), flush=True)
    states = nxt

# For an integral anchor with slack s, the exact base-three condition is
# (some R3 row <= s) and (no R4 row <= s). Save this finite projection
# and the reduced doubled inequalities B*x >= -s[lift] (zero at lift=-1).
out = os.path.join(tempfile.mkdtemp(prefix="ktt-width4-"), "anchored.npz")
np.savez_compressed(out, F4=F4, A=A, B=B, lift=lift, G=G,
                    vertices4=v4, vertices8=v8, interior8=int8,
                    kernel8=np.array(K, dtype=int), R3=levels[3], R4=levels[4])
print("exact projection data:", out, flush=True)
```
