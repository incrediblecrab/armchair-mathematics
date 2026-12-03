```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, prod
import numpy as np
from sympy import Matrix

# Simple-coroot coordinates, Bourbaki numbering: 1-3-4-5-6, with 2 on 4.
I = np.eye(6, dtype=np.int64)
C = 2 * I
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6)]:
    C[i-1, j-1] = C[j-1, i-1] = -1
D = I[:, [5, 1, 4, 3, 2, 0]]
R = [I.copy() for _ in range(6)]
for i in range(6):
    R[i][i] -= C[i]
highest = np.array([1, 2, 2, 3, 2, 1])
assert np.array_equal(C @ highest, I[1])

def weyl(J):
    todo = [I]
    seen = {I.tobytes()}
    for w in todo:
        for i in J:
            v = R[i] @ w
            k = v.tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(v)
    return np.stack(todo)

def torus_types(W, J):
    seen = set()
    for w in W:
        m = w @ D
        if m.tobytes() in seen:
            continue
        todo = [m]
        seen.add(m.tobytes())
        for a in todo:
            for i in J:
                b = R[i] @ a @ R[i]
                k = b.tobytes()
                if k not in seen:
                    seen.add(k)
                    todo.append(b)
        assert len(W) % len(todo) == 0
        yield m, len(W) // len(todo)
    assert len(seen) == len(W)

def torus(m):
    # Fixed points of 2m on (Q/Z)^6: columns of (2m-I)^(-1) generate them.
    A = Matrix(2*m - I)
    n = abs(int(A.det()))
    B = n * A.inv()
    assert all(v.is_Integer for v in B)
    gens = [tuple(int(v) % n for v in B[:, j]) for j in range(6)]
    pts = [(0,)*6]
    seen = set(pts)
    for x in pts:
        for g in gens:
            y = tuple((a+b) % n for a, b in zip(x, g))
            if y not in seen:
                seen.add(y)
                pts.append(y)
    assert len(pts) == n
    ans = []
    for x in pts:
        h = gcd(n, *x)
        ans.append((n//h, tuple(a//h for a in x)))
    return ans

@cache
def parent(point):
    # Unique closed fundamental alcove representative modulo the coroot lattice.
    d, x = point
    v = np.array(x)
    while True:
        b = C @ v
        neg = np.flatnonzero(b < 0)
        if neg.size:
            i = neg[0]
            v[i] -= b[i]
        elif v[1] > d:
            v -= (v[1] - d) * highest
        else:
            return d, tuple(map(int, v))

Jall = tuple(range(6))
W = weyl(Jall)
assert len(W) == 51840
positive = np.array(sorted({tuple(v) for v in W[:, :, 0] if np.all(v >= 0)}))
assert positive.shape == (36, 6)

# Independent mass calculation: average the torus fraction over W conjugacy
# types in WD. A semisimple element lies in |C(s)|_2^2 rational maximal tori.
torus_mass = defaultdict(Fraction)
ntypes = 0
for m, cw in torus_types(W, Jall):
    pts = torus(m)
    for k, n in Counter(map(parent, pts)).items():
        torus_mass[k] += Fraction(n, cw * len(pts))
    ntypes += 1
keys = sorted(torus_mass)
assert len(keys) == 64 and sum(torus_mass.values()) == 1

def centralizer(point):
    d, v = point
    x = np.array(v)
    pos = positive[(positive @ C @ x) % d == 0]
    S = W[np.all((W @ x - x) % d == 0, axis=1)]
    candidates = W[np.all((2*(W @ (D @ x)) - x) % d == 0, axis=1)] @ D
    assert len(candidates) == len(S)
    # Select the unique rational torus type preserving the positive system
    # of C(s). Its Borel and rational Bruhat cells give the centralizer order.
    based = candidates[np.all(candidates.sum(axis=1) @ pos.T > 0, axis=1)]
    assert len(based) == 1
    m = based[0]
    rational_weyl = S[np.all(S @ m == m @ S, axis=(1, 2))]
    lengths = (rational_weyl.sum(axis=1) @ pos.T < 0).sum(axis=1)
    c2 = 2**len(pos)
    t = abs(int(Matrix(2*m - I).det()))
    c = c2 * t * sum(2**int(a) for a in lengths)
    assert c & -c == c2
    assert Fraction(c2*c2, c) == torus_mass[point]
    return c, Fraction(c2*c2, c)

central = dict((k, centralizer(k)) for k in keys)
total = sum(v[1] for v in central.values())
cover_order = 2**36 * prod(2**i - (-1)**i for i in [2, 5, 6, 8, 9, 12])
assert central[keys[0]][0] == cover_order and total == 1
simple_order = cover_order // 3
print("parent torus types, semisimple classes, total mass, simple order:",
      ntypes, len(keys), total, simple_order)

def flag_count(U):
    fixed = U[np.all(U @ D == D @ U, axis=(1, 2))]
    lengths = (fixed.sum(axis=1) @ positive.T < 0).sum(axis=1)
    return sum(2**int(a) for a in lengths)

flags = flag_count(W)
misses = []
for deleted in [(1, 6), (3, 5), (2,), (4,)]:
    J = tuple(i for i in Jall if i+1 not in deleted)
    U = weyl(J)
    hit, seen = set(), set()
    levi_classes = 0
    for m, _ in torus_types(U, J):
        for point in torus(m):
            if point in seen:
                continue
            d, v = point
            seen.update((d, tuple(x)) for x in (U @ np.array(v)) % d)
            hit.add(parent(point))
            levi_classes += 1
    assert hit <= set(keys)
    missing = set(keys) - hit
    misses.append(missing)
    delta = sum(central[k][1] for k in missing)
    derangements = delta * simple_order
    assert derangements.denominator == 1 and flags % flag_count(U) == 0
    print("deleted", deleted, "degree", flags // flag_count(U),
          "Levi classes", levi_classes, "unmarked IDs",
          [i for i, k in enumerate(keys, 1) if k in missing])
    print("delta", delta, "D", derangements, "gap", delta - Fraction(89, 325),
          "325D-89|G|", 325*derangements - 89*simple_order)

# Group orbit IDs by intrinsic data to shorten the final certificate.
groups = defaultdict(list)
for i, k in enumerate(keys, 1):
    groups[k[0], central[k][0], tuple(int(k in s) for s in misses)].append(i)
print("order(s), |C(s)| in cover, four unmarked bits, IDs:")
for (d, c, bits), ids in sorted(groups.items()):
    print(d, c, ''.join(map(str, bits)), ','.join(map(str, ids)))
for d, c in sorted({(d, c) for d, c, bits in groups}):
    rows = [(bits, ids) for (a, b, bits), ids in groups.items() if (a, b) == (d, c)]
    if len(rows) > 1:
        print("distinguishing alcove numerators for", d, c,
              [(bits, [keys[i-1][1] for i in ids]) for bits, ids in rows])
```
