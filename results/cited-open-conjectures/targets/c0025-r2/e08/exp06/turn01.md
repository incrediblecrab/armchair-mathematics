```python
from collections import defaultdict, deque
from fractions import Fraction
from itertools import product
import numpy as np
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

qs = (3, 5, 7, 9, 11, 13, 17, 19, 23)
target = Fraction(89, 325)
I = np.eye(4, dtype=np.int64)
# Cartan rows are coroots; matrices act on character columns.
A = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
gens = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    gens.append(s)

W = {I.tobytes(): I}
queue = deque([I])
while queue:
    w = queue.popleft()
    for s in gens:
        v = s @ w
        if v.tobytes() not in W:
            W[v.tobytes()] = v
            queue.append(v)
assert len(W) == 1152

def root_orbit(i):
    return {tuple(map(int, w[:, i])) for w in W.values()}

short, long = root_orbit(2), root_orbit(0)
assert len(short) == len(long) == 24 and not short & long
roots = np.array(sorted(short | long))
# An involution with 16 negative root spaces has centralizer B4.
b4 = [np.array(x) for x in product(range(2), repeat=4)
      if np.count_nonzero((roots @ x) % 2) == 16]
assert len(b4) == 3
assert all(not np.any((np.array(sorted(long)) @ x) % 2) for x in b4)

def pair(a):
    t = tuple(map(int, a))
    return max(t, tuple(-x for x in t))

todo = set(W)
mass = defaultdict(Fraction)
class_rows = []
while todo:
    key = min(todo)
    w = W[key]
    todo.remove(key)
    queue = deque([w])
    size = 1
    while queue:
        v = queue.popleft()
        for s in gens:
            x = s @ v @ s
            k = x.tobytes()
            if k in todo:
                todo.remove(k)
                size += 1
                queue.append(x)
    if any(not np.any((w.T @ x - x) % 2) for x in b4):
        continue

    # In a triality torus, if no short root vanishes on t, then
    # C_G(t) is connected and all its roots are long. The three B4
    # involutions are central in it and are cycled by Frobenius.
    # Hence every element with semisimple part conjugate to t misses H.
    remaining = {pair(a) for a in short}
    orbits = []
    while remaining:
        a = min(remaining)
        orbit = []
        while a in remaining:
            remaining.remove(a)
            orbit.append(a)
            a = pair(w @ a)
        orbits.append(orbit)
    assert len(orbits) <= 4

    M = Matrix(w.tolist())
    counts = []
    for q in qs:
        B = q*M - eye(4)
        torus = abs(int(B.det()))
        good = torus
        for mask in range(1, 1 << len(orbits)):
            S = [a for i, orb in enumerate(orbits) if (mask >> i) & 1
                 for a in orb]
            index = abs(int(hermite_normal_form(
                B.row_join(Matrix(S).T)).det()))
            good += (-1)**mask.bit_count() * index
        assert 0 <= good <= torus
        # Maximal-torus averaging for a condition on semisimple parts;
        # this counts mixed elements as well, not just regular torus elements.
        mass[q] += Fraction(size * good, len(W) * torus)
        counts.append((good, torus))
    class_rows.append((size, str(M.charpoly().as_expr()),
                       sorted(map(len, orbits)), counts))

assert sum(row[0] for row in class_rows) == 384
print("W-class size | characteristic polynomial | short-pair orbit lengths | good/torus at q=3")
for size, poly, lengths, counts in sorted(class_rows):
    print(size, poly, lengths, "%d/%d" % counts[0])
print("q | certified derangement mass | exact excess over 89/325")
for q in qs:
    print(q, mass[q], mass[q] - target)
```
