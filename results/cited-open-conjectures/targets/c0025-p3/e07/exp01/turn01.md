```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
import numpy as np
from sympy import Matrix

# Simple-coroot coordinates, Bourbaki numbering; P1 omits node 1.
I = np.eye(6, dtype=np.int32)
A = 2 * I
for i, j in [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]:
    A[i, j] = A[j, i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def weyl(gens, expected):
    group = [I]
    unseen = {I.tobytes()}
    for w in group:
        for s in gens:
            v = s @ w
            k = v.tobytes()
            if k not in unseen:
                unseen.add(k)
                group.append(v)
    assert len(group) == expected
    classes = []
    for w in group:
        k = w.tobytes()
        if k not in unseen:
            continue
        unseen.remove(k)
        orbit = [w]
        for v in orbit:
            for s in gens:
                z = s @ v @ s
                k = z.tobytes()
                if k in unseen:
                    unseen.remove(k)
                    orbit.append(z)
        classes.append((w, len(orbit)))
    assert not unseen and sum(n for _, n in classes) == expected
    return np.stack(group), classes

W, wc = weyl(S, 51840)
L, lc = weyl(S[1:], 1920)
assert len(wc) == 25

def kernel(w):
    B = Matrix((2*w - I).tolist())
    n = abs(int(B.det()))
    assert n % 2 == 1
    # The columns of B^{-1} generate B^{-1} Z^6 / Z^6.
    J = n * B.inv()
    assert all(t.is_Integer for t in J)
    cols = np.array(J.tolist(), dtype=np.int64).T
    zero = (0,)*6
    seen = {zero}
    points = [zero]
    for v in points:
        for col in cols:
            z = tuple(map(int, (v + col) % n))
            if z not in seen:
                seen.add(z)
                points.append(z)
    assert len(points) == n
    result = []
    for v in points:
        h = gcd(n, *v)
        result.append((n//h, tuple(x//h for x in v)))
    return result

ambient_tori = [(size, kernel(w)) for w, size in wc]
levi_tori = [kernel(w) for w, _ in lc]
ambient_points = {v for _, torus in ambient_tori for v in torus}
levi_points = {v for torus in levi_tori for v in torus}

def labels(points, group):
    # Use the lexicographically least numerator of the Weyl orbit.
    by_order = defaultdict(list)
    for d, v in points:
        by_order[d].append(v)
    out = {}
    for d, vs in by_order.items():
        assert d**6 < 2**63
        radix = np.array([d**i for i in reversed(range(6))], dtype=np.int64)
        todo = {int(radix @ v): v for v in vs}
        while todo:
            v = next(iter(todo.values()))
            images = (group @ np.array(v, dtype=np.int32)) % d
            codes = images @ radix
            least = tuple(map(int, images[codes.argmin()]))
            hits = set(codes.tolist()).intersection(todo)
            for k in hits:
                out[d, todo.pop(k)] = (d, least)
    return out

label = labels(ambient_points | levi_points, W)
levi_label = labels(levi_points, L)
marked = {label[p] for p in levi_points}
all_classes = {label[p] for p in ambient_points}
assert len(all_classes) == 64 and len(set(levi_label.values())) == 32
assert marked <= all_classes
assert all(d % 13 and d % 73 for d, _ in marked)

# First count: torus/semisimple-element pairs, by ambient semisimple class.
pair_mass = Counter()
for size, torus in ambient_tori:
    per_point = Fraction(size, len(W)*len(torus))
    for p in torus:
        pair_mass[label[p]] += per_point

# Independent count: the rational Bruhat order formula in each centralizer.
roots = np.unique(W[:, :, 0], axis=0)
positive = roots[(roots >= 0).all(axis=1)]
assert len(roots) == 72 and len(positive) == 36

def centralizer(d, v):
    x = np.array(v, dtype=np.int32)
    R = positive[(positive @ A @ x) % d == 0].T
    orbit = (W @ x) % d
    stabilizer = W[(orbit == x).all(axis=1)]
    twists = W[((2*orbit - x) % d == 0).all(axis=1)]
    # Choose the rational Frobenius twist preserving positive roots of C.
    f = next(w for w in twists if (w @ R >= 0).all())
    fixed = stabilizer[((stabilizer @ f) == (f @ stabilizer)).all(axis=(1, 2))]
    flag_count = 0
    for start in range(0, len(fixed), 512):
        images = fixed[start:start+512] @ R
        lengths = (images < 0).any(axis=1).sum(axis=1)
        flag_count += sum(1 << int(k) for k in lengths)
    part2 = 1 << R.shape[1]
    torus_order = abs(int(Matrix((2*f-I).tolist()).det()))
    order = part2 * torus_order * flag_count
    assert (order & -order) == part2
    return order, Fraction(part2**2, order)

G = 2**36 * prod(2**i-1 for i in (2, 5, 6, 8, 9, 12))
P = 2**36 * prod(2**i-1 for i in (2, 4, 5, 6, 8))
assert G == 139503 * P
orders, mass = {}, {}
for p in sorted(all_classes):
    orders[p], mass[p] = centralizer(*p)
    assert mass[p] == pair_mass[p] and G % orders[p] == 0, p
assert orders[1, (0,)*6] == G
assert sum(mass.values()) == 1

missed = all_classes - marked
delta = sum(mass[p] for p in missed)
D = G * delta
assert D.denominator == 1
print("Weyl classes (ambient, Levi):", len(wc), len(lc))
print("semisimple classes (ambient, Levi before fusion, marked, missed):",
      len(all_classes), len(set(levi_label.values())), len(marked), len(missed))
print("all 64 weights agree class by class with torus count; total:", sum(mass.values()))
print("degree, |G|, derangements:", G//P, G, D)
print("delta:", delta, "difference from 89/325:", delta-Fraction(89,325))

# Compress the certificate using powers prime to d. Each listed exponent k
# represents one distinct missed class with parameter k*v/d mod Z^6.
witness = {label[p]: p for p in sorted(ambient_points)}
left = set(missed)
print("d | numerator v | exponents k | |C_G(s)| | combined weight")
while left:
    p = min(left)
    d, v = p
    _, z = witness[p]
    exponents = {}
    for k in range(1, d+1):
        if gcd(k, d) == 1:
            t = label[d, tuple((k*a) % d for a in z)]
            exponents.setdefault(t, k)
    assert set(exponents) <= left and all(orders[t] == orders[p] for t in exponents)
    print(d, v, sorted(exponents.values()), orders[p], len(exponents)*mass[p], sep=" | ")
    left.difference_update(exponents)
```
