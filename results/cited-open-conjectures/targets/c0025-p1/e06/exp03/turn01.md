```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Simple-coroot coordinates, Bourbaki numbering. Delete node 2 for the Levi.
I = np.eye(6, dtype=np.int64)
A = 2 * I.copy()
for i, j in [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]:
    A[i, j] = A[j, i] = -1
theta = I[:, [5, 1, 4, 3, 2, 0]].astype(np.int8)
highest = np.array([1, 2, 2, 3, 2, 1])
assert np.array_equal(A @ highest, I[1])

def reflections(B):
    E = np.eye(len(B), dtype=np.int8)
    return np.array([E - np.outer(E[i], B[i]) for i in range(len(B))],
                    dtype=np.int8)

S = reflections(A)
roots = {tuple(I[0])}
todo = list(roots)
while todo:
    for r in S @ np.array(todo.pop()):
        k = tuple(r)
        if k not in roots:
            roots.add(k)
            todo.append(k)
positive = np.array(sorted(r for r in roots if min(r) >= 0))
assert len(positive) == 36

# Enumerate W.theta, then partition it by W-conjugation. A twisted torus
# type occurs in the Levi iff its class intersects W(A5).theta. The latter
# coset is exactly the stabilizer of the node-2 fundamental weight in W.theta.
todo = [theta]
coset = {theta.tobytes()}
while todo:
    for v in S @ todo.pop():
        k = v.tobytes()
        if k not in coset:
            coset.add(k)
            todo.append(v)
assert len(coset) == 51840

types = []
levi_size = 0
while coset:
    rep = np.frombuffer(coset.pop(), dtype=np.int8).reshape(6, 6)
    todo = [rep]
    size = meets = 0
    while todo:
        v = todo.pop()
        size += 1
        meets += int(np.array_equal(v[1], I[1]))
        for y in (S @ v) @ S:
            k = y.tobytes()
            if k in coset:
                coset.remove(k)
                todo.append(y)
    assert 51840 % size == 0
    types.append((rep.astype(np.int64), 51840 // size, bool(meets)))
    levi_size += meets
assert len(types) == 25 and levi_size == 720

def torus_points(q, v):
    M = sp.Matrix(q * v - I)
    d = abs(int(M.det()))
    h = hermite_normal_form(M)
    box = np.array(list(product(*(range(int(h[i, i])) for i in range(6)))),
                   dtype=np.int64)
    adj = np.array((d * M.inv()).tolist(), dtype=np.int64)
    assert np.array_equal((q * v - I) @ adj, d * I)
    x = (box @ adj.T) % d
    assert len(np.unique(x, axis=0)) == d
    return d, x

def class_keys(d, points):
    # The closed affine Weyl alcove gives a unique representative modulo
    # the coroot lattice and W. Normalize to the actual element order.
    x = points.copy()
    for _ in range(128):
        for i in range(6):
            x[:, i] -= np.minimum(x @ A[:, i], 0)
        x -= np.maximum(x[:, 1] - d, 0)[:, None] * highest
        if np.all(x @ A >= 0) and np.all(x[:, 1] <= d):
            break
    else:
        raise ArithmeticError("alcove reduction failed")
    k = np.column_stack((np.full(len(x), d), x))
    return k // np.gcd.reduce(k, axis=1)[:, None]

@lru_cache(None)
def fixed_length_counts(cartan, perm):
    # Bruhat cells for a rational Borel of the connected centralizer.
    m = len(perm)
    E = np.eye(m, dtype=np.int8)
    P = E[:, list(perm)]
    generators = reflections(np.array(cartan).reshape(m, m))
    seen = {E.tobytes()}
    layer = [E]
    counts = []
    while layer:
        next_layer = []
        fixed = 0
        for w in layer:
            fixed += int(np.array_equal(w @ P, P @ w))
            for y in generators @ w:
                k = y.tobytes()
                if k not in seen:
                    seen.add(k)
                    next_layer.append(y)
        counts.append(fixed)
        layer = next_layer
    return counts

@lru_cache(None)
def torus_order(q, vflat):
    return abs(int(sp.Matrix(q * np.array(vflat).reshape(6, 6) - I).det()))

def centralizer(q, v, d, x):
    pos = positive[(positive @ A @ x) % d == 0]
    N = len(pos)
    if not N:
        return torus_order(q, tuple(v.flat)), 0
    decomposable = {tuple(a + b) for a in pos for b in pos}
    U = np.array([a for a in pos if tuple(a) not in decomposable]).T
    B = U.T @ A @ U
    # Change the torus twist by a centralizer Weyl element until it
    # preserves the positive system, giving a rational Borel and torus.
    b = v.copy()
    for _ in range(N + 1):
        neg = np.flatnonzero((b @ U).sum(axis=0) < 0)
        if not len(neg):
            break
        a = U[:, neg[0]]
        b = b @ (I - np.outer(a, a @ A))
    cols = list(map(tuple, U.T))
    perm = tuple(cols.index(tuple(a)) for a in (b @ U).T)
    counts = fixed_length_counts(tuple(B.flat), perm)
    flag_count = sum(n * q**i for i, n in enumerate(counts))
    return q**N * torus_order(q, tuple(b.flat)) * flag_count, N

def runs(numbers):
    intervals = []
    for n in numbers:
        if intervals and intervals[-1][1] == n - 1:
            intervals[-1][1] = n
        else:
            intervals.append([n, n])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in intervals)

for q in (2, 3):
    marked, witness = set(), {}
    torus_mass = defaultdict(Fraction)
    for v, z, in_levi in types:
        d, points = torus_points(q, v)
        keys, indices, counts = np.unique(class_keys(d, points), axis=0,
                                          return_index=True, return_counts=True)
        for row, i, n in zip(keys, indices, counts):
            k = tuple(map(int, row))
            witness.setdefault(k, (v, d, points[i]))
            torus_mass[k] += Fraction(int(n), z * d)
            if in_levi:
                marked.add(k)
    assert len(witness) == q**6
    assert sum(torus_mass.values()) == 1

    orderG = q**36
    for degree in (2, 5, 6, 8, 9, 12):
        orderG *= q**degree - (-1)**degree
    mass, central, root_count = {}, {}, {}
    for k, args in witness.items():
        C, N = centralizer(q, *args)
        assert orderG % C == 0 and C % q**N == 0 and (C // q**N) % q != 0
        mass[k] = Fraction(q**(2*N), C)
        # Independent check on each individual class via rational torus averaging.
        assert mass[k] == torus_mass[k], (q, k, C, N, mass[k], torus_mass[k])
        central[k], root_count[k] = C, N
    assert central[(1, 0, 0, 0, 0, 0, 0)] == orderG
    assert sum(mass.values()) == 1

    missing = witness.keys() - marked
    delta = sum(mass[k] for k in missing)
    gap = delta - Fraction(89, 325)
    print("q =", q, "ambient =", len(witness), "marked =", len(marked),
          "unmarked =", len(missing), "all-class mass =", sum(mass.values()))
    print("delta =", delta, "gap =", gap, "nonregular derangement mass =",
          sum(mass[k] for k in missing if root_count[k]), flush=True)
    # Compact identifiers: order d and zero-based lexicographic rank of the
    # reduced alcove numerator among all rational classes of that order.
    by_order = defaultdict(list)
    for k in sorted(witness):
        by_order[k[0]].append(k)
    print("order; total classes of order; centralizer order: unmarked ranks")
    for d, kk in sorted(by_order.items()):
        groups = defaultdict(list)
        for i, k in enumerate(kk):
            if k in missing:
                groups[central[k]].append(i)
        if groups:
            print(d, len(kk), ";", "; ".join(f"{c}: {runs(ii)}"
                                             for c, ii in sorted(groups.items())))
```
