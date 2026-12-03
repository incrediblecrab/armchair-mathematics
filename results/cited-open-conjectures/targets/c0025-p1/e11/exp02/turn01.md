```python
from collections import Counter
from fractions import Fraction as F
from math import prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

# Bourbaki numbering; the cocharacter lattice is the simple coroot lattice.
C = 2 * np.eye(7, dtype=np.int64)
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7)]:
    C[i-1, j-1] = C[j-1, i-1] = -1
theta = np.array([2, 2, 3, 4, 3, 2, 1])
theta_pair = C @ theta

def reflect(v, i):
    return tuple(v[j] - v[i] * int(C[j, i]) for j in range(7))

weights = [(0, 0, 0, 0, 0, 0, 1)]
index = {weights[0]: 0}
for v in weights:
    for i in range(7):
        u = reflect(v, i)
        if u not in index:
            index[u] = len(weights)
            weights.append(u)
assert len(weights) == 56
S = np.array([[index[reflect(v, i)] for v in weights] for i in range(7)],
             dtype=np.uint8)
identity = np.arange(56, dtype=np.uint8)

# Encode w uniquely as R[i] h, where R[i](0)=i and h belongs to W(E6).
R = [None] * 56
R[0] = identity
queue = [0]
for i in queue:
    for s in S:
        j = int(s[i])
        if R[j] is None:
            R[j] = s[R[i]]
            queue.append(j)
R = np.stack(R)
Ri = np.argsort(R, axis=1).astype(np.uint8)

H = [identity]
known = {identity.tobytes()}
for h in H:
    for s in S[:6]:
        u = s[h]
        k = u.tobytes()
        if k not in known:
            known.add(k)
            H.append(u)
H = np.stack(H)
del known
nh = len(H)
assert nh == 51840 and np.all(H[:, 0] == 0)

rem = H
base = []
while len(rem) > 1:
    j = int(np.argmin(np.sum(rem == identity, axis=0)))
    base.append(j)
    rem = rem[rem[:, j] == j]
assert len(base) <= 10
place = np.array([64**i for i in range(len(base))], dtype=np.int64)
keys = H[:, base] @ place
sorter = np.argsort(keys)
H, keys = H[sorter], keys[sorter]
assert np.all(keys[1:] > keys[:-1])
probes = np.array([0] + base)

def conjugate_ids(i, h, s):
    image = s[R[i[:, None], H[h[:, None], s[probes]]]]
    j = image[:, 0].astype(np.int32)
    key = Ri[j[:, None], image[:, 1:]] @ place
    k = np.searchsorted(keys, key)
    assert np.array_equal(keys[k], key)
    return j * nh + k.astype(np.int32)

# Exact class sizes: connected components under conjugation by simple reflections.
nw = 56 * nh
seen = np.zeros(nw, dtype=bool)
classes = []
start = 0
while start < nw:
    if seen[start]:
        left = np.flatnonzero(~seen[start:])
        if not len(left):
            break
        start += int(left[0])
    frontier = np.array([start], dtype=np.int32)
    seen[start] = True
    size = 0
    while len(frontier):
        size += len(frontier)
        i, h = np.divmod(frontier, nh)
        nxt = []
        for s in S:
            z = conjugate_ids(i, h, s)
            z = z[~seen[z]]
            seen[z] = True
            if len(z):
                nxt.append(z)
        if not nxt:
            break
        frontier = np.concatenate(nxt)
    i, h = divmod(start, nh)
    assert nw % size == 0
    classes.append((R[i, H[h]], nw // size))
    start += 1
assert seen.all() and len(classes) == 60
assert sum(F(1, c) for _, c in classes) == 1
print("Weyl classes:", len(classes), "Weyl order:", nw, flush=True)

def torus(w):
    B = 2*w - sp.eye(7)
    D = smith_normal_form(B, domain=sp.ZZ)
    d = abs(int(D[-1, -1]))
    K = d * B.inv()
    assert all(a.is_Integer for a in K)
    generators = np.array(K.tolist(), dtype=np.int64).T % d
    X = np.zeros((1, 7), dtype=np.int64)
    for v in generators:
        old = set(map(tuple, X))
        u = v.copy()
        blocks = []
        while tuple(u) not in old:
            blocks.append((X + u) % d)
            u = (u + v) % d
        if blocks:
            X = np.concatenate([X, *blocks])
    assert len(X) == abs(int(B.det())) == len(set(map(tuple, X)))
    assert not np.any((X @ np.array(B.tolist(), dtype=np.int64).T) % d)
    return d, X

def alcove(X, d):
    Y = X.copy()
    for _ in range(1000):
        moved = False
        for i in range(7):
            a = np.minimum(Y @ C[i], 0)
            if np.any(a):
                Y[:, i] -= a
                moved = True
        a = np.maximum(Y @ theta_pair - d, 0)
        if np.any(a):
            Y -= a[:, None] * theta
            moved = True
        if not moved:
            return Y
    raise ArithmeticError("alcove folding did not terminate")

V = sp.Matrix(weights).T
piv = list(V.rref()[1])
Vi = V[:, piv].inv()
mass = Counter()
marked = set()
weyl_only = F(0)
visits = 0
for g, c in classes:
    char_matrix = V[:, [int(g[j]) for j in piv]] * Vi
    w = char_matrix.inv().T
    d, X = torus(w)
    Y = alcove(X, d)
    assert np.array_equal(Y, alcove(2*X, d))
    common = np.gcd(d, np.gcd.reduce(Y, axis=1))
    labels = Counter(map(tuple, np.column_stack(
        (d // common, Y // common[:, None])).tolist()))
    visits += len(X)
    if np.any(g == identity):
        marked.update(labels)
    else:
        weyl_only += F(1, c)
    for label, count in labels.items():
        mass[label] += F(count, c * len(X))

missing = mass.keys() - marked
covered = sum(mass[k] for k in marked)
delta = sum(mass[k] for k in missing)
assert len(mass) == 128 and covered + delta == sum(mass.values()) == 1
assert delta <= weyl_only
group_order = 2**63 * prod(2**i - 1 for i in (2, 6, 8, 10, 12, 14, 18))
parabolic_order = 2**63 * prod(2**i - 1 for i in (2, 5, 6, 8, 9, 12))
assert group_order % parabolic_order == 0 and (group_order * delta).denominator == 1
print("degree:", group_order // parabolic_order, "group order:", group_order)
print("torus visits:", visits, "labels:", len(mass),
      "marked:", len(marked), "unmarked:", len(missing))
print("unrestricted mass:", covered + delta, "marked mass:", covered)
print("full delta:", delta, "derangement count:", group_order * delta)
print("delta - 89/325:", delta - F(89, 325))
print("Weyl-only estimate:", weyl_only, "overcount:", weyl_only - delta)
print("Unmarked certificate (semisimple order, number of labels, mass per label):")
rows = Counter((k[0], mass[k]) for k in missing)
for (order, weight), n in sorted(rows.items()):
    print(order, n, weight)
```
