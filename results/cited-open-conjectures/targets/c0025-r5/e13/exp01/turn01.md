```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod
import numpy as np
import sympy as sp

E = np.eye(6, dtype=np.int64)
A = 2 * E
for i, j in [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
S = [E - np.outer(e, e @ A) for e in E]

# Simple-coroot coordinates, column action; words multiply left to right.
W = [(E, "")]
seen = {E.tobytes()}
for x, word in W:
    for j, s in enumerate(S, 1):
        y = x @ s
        k = y.tobytes()
        if k not in seen:
            seen.add(k)
            W.append((y, word + str(j)))
assert len(W) == 51840
unassigned = seen.copy()
classes = []
for w, word in W:
    if w.tobytes() not in unassigned:
        continue
    orbit = [w]
    unassigned.remove(w.tobytes())
    for x in orbit:
        for s in S:
            y = s @ x @ s
            k = y.tobytes()
            if k in unassigned:
                unassigned.remove(k)
                orbit.append(y)
    assert len(W) % len(orbit) == 0
    classes.append((w, word or "id", len(W) // len(orbit)))
assert not unassigned and len(classes) == 25
assert sum(Fraction(1, c) for _, _, c in classes) == 1

def vector_orbit(v):
    points = [v]
    keys = {v.tobytes()}
    for x in points:
        for s in S:
            y = s @ x
            k = y.tobytes()
            if k not in keys:
                keys.add(k)
                points.append(y)
    return np.array(points)

roots = np.array([r for r in vector_orbit(E[0]) if np.all(r >= 0)])
assert len(roots) == 36
pairings = roots @ A
reflections = [E - np.outer(r, a) for r, a in zip(roots, pairings)]

# W/W_I is the orbit of 3 times the omitted fundamental coweight.
B = np.array((3 * sp.Matrix(A).inv()).tolist(), dtype=np.int64)
assert np.array_equal(A @ B, 3 * E)
X = [vector_orbit(B[:, i].copy()) for i in range(3)]
assert list(map(len, X)) == [27, 72, 216]
indices = [{v.tobytes(): j for j, v in enumerate(points)} for points in X]

def perm(i, m):
    return np.array([indices[i][v.tobytes()] for v in X[i] @ m.T])

root_perms = [[perm(i, s).tolist() for s in reflections] for i in range(3)]

@lru_cache(None)
def component_labels(i, active):
    parent = list(range(len(X[i])))
    def find(j):
        while parent[j] != j:
            parent[j] = parent[parent[j]]
            j = parent[j]
        return j
    for a in active:
        for j, k in enumerate(root_perms[i][a]):
            if j < k:
                parent[find(j)] = find(k)
    return np.array([find(j) for j in range(len(parent))])

def torus(w):
    m = sp.Matrix(2*w - E)
    d = abs(int(m.det()))
    # Columns of d*m^{-1} generate the kernel numerators modulo d.
    gens = np.array((d * m.inv()).tolist(), dtype=np.int64).T
    points = [np.zeros(6, dtype=np.int64)]
    keys = {points[0].tobytes()}
    for x in points:
        for g in gens:
            y = (x + g) % d
            k = y.tobytes()
            if k not in keys:
                keys.add(k)
                points.append(y)
    T = np.array(points)
    assert len(T) == d and not np.any((T @ (2*w-E).T) % d)
    return d, T

delta = [Fraction(0) for _ in X]
print("word |C_W(w)| |T_w| N1 N2 N3")
for w, word, c in classes:
    d, T = torus(w)
    patterns = Counter(tuple(np.flatnonzero(row == 0))
                       for row in (T @ pairings.T) % d)
    counts = []
    for i in range(3):
        p = perm(i, w)
        missing = 0
        for active, multiplicity in patterns.items():
            labels = component_labels(i, active)
            if not np.any(labels == labels[p]):
                missing += multiplicity
        counts.append(missing)
        delta[i] += Fraction(missing, c*d)
    print(word, c, d, *counts)

degrees = (2, 5, 6, 8, 9, 12)
odd_part = prod(2**k - 1 for k in degrees)
G = 2**36 * odd_part
print("|E6(2)| =", G)
for i, (x, levi) in enumerate(zip(delta, [(2,4,5,6,8), (2,3,4,5,6), (2,2,3,4,5)]), 1):
    index = Fraction(odd_part, prod(2**k - 1 for k in levi))
    D = x * G
    assert D.denominator == index.denominator == 1
    print(f"P{i}: degree={index} D={D} delta={x} 325*delta-89={325*x-89}")
assert delta[0] == Fraction(109708076, 272449359)
```
