```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, prod
import numpy as np
from sympy import Matrix

I = np.eye(6, dtype=np.int64)
C = 2 * I
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6)]:
    C[i-1, j-1] = C[j-1, i-1] = -1
sigma = I[:, [5, 1, 4, 3, 2, 0]]
theta = np.array([1, 2, 2, 3, 2, 1])
rho = np.array([8, 11, 15, 21, 15, 8])
assert np.array_equal(theta @ C, I[1]) and np.all(C @ rho == 1)

def reflection(a):
    return I - np.outer(a, a @ C)

gens = [reflection(a) for a in I]
levi_gens = [gens[i] for i in [0, 2, 3, 4, 5]]

def orbit(x, gs):
    points = [x]
    seen = {x.tobytes()}
    for y in points:
        for g in gs:
            z = g @ y
            k = z.tobytes()
            if k not in seen:
                seen.add(k)
                points.append(z)
    return points

roots = np.array([a for a in orbit(I[0], gens) if np.all(a >= 0)])
assert len(roots) == 36

def torus_types(gs, group):
    remaining = {(w @ sigma).tobytes() for w in group}
    for w in group:
        h = w @ sigma
        if h.tobytes() not in remaining:
            continue
        remaining.remove(h.tobytes())
        cl = [h]
        for x in cl:
            for g in gs:
                y = g @ x @ g
                k = y.tobytes()
                if k in remaining:
                    remaining.remove(k)
                    cl.append(y)
        yield h, len(cl)
    assert not remaining

def torus_points(h):
    A = Matrix((2*h - I).tolist())
    d = abs(int(A.det()))
    cols = np.array((d*A.inv()).tolist(), dtype=np.int64).T
    zero = np.zeros(6, dtype=np.int64)
    points, seen = [zero], {zero.tobytes()}
    for x in points:
        for a in cols:
            y = (x + a) % d
            k = y.tobytes()
            if k not in seen:
                seen.add(k)
                points.append(y)
    assert len(points) == d
    for x in points:
        t = tuple(map(int, x))
        b = gcd(d, *t)
        yield d//b, tuple(u//b for u in t)

@cache
def ambient_label(d, t):
    # Closed affine Weyl alcove, on the simply connected coroot lattice.
    x = np.array(t)
    while True:
        p = C @ x
        neg = np.flatnonzero(p < 0)
        if len(neg):
            i = neg[0]
            x[i] -= p[i]
        elif x[1] > d:
            x -= (x[1] - d)*theta
        else:
            return d, tuple(map(int, x))

def enumerate_tori(gs, levi=False):
    W = orbit(I, gs)
    assert len(W) == (720 if levi else 51840)
    WL = np.array(W) if levi else None
    samples, weights, levi_classes = {}, Counter(), set()
    for h, n in torus_types(gs, W):
        pts = list(torus_points(h))
        weight = Fraction(n, len(W)*len(pts))
        for d, t in pts:
            k = ambient_label(d, t)
            samples.setdefault(k, (h, d, t))
            weights[k] += weight
            if levi:
                images = (WL @ np.array(t)) % d
                levi_classes.add((d, min(map(tuple, images.tolist()))))
    assert sum(weights.values()) == 1
    return samples, weights, len(levi_classes)

ambient, torus_mass, _ = enumerate_tori(gens)
levi, _, nlevi = enumerate_tori(levi_gens, True)
assert len(ambient) == 64 and nlevi == 32 and levi.keys() <= ambient.keys()

@cache
def bruhat_factor(simple, hbytes):
    h = np.frombuffer(hbytes, dtype=np.int64).reshape(6, 6)
    gs = [reflection(np.array(a)) for a in simple]
    queue, seen = [(I, 0)], {I.tobytes()}
    flag_count = 0
    for w, length in queue:
        if np.array_equal(w @ h, h @ w):
            flag_count += 2**length
        for g in gs:
            z = g @ w
            k = z.tobytes()
            if k not in seen:
                seen.add(k)
                queue.append((z, length+1))
    return flag_count * abs(int(Matrix((2*h-I).tolist()).det()))

def centralizer(h, d, t):
    positive = roots[(roots @ C @ np.array(t)) % d == 0]
    sums = {tuple(a+b) for a in positive for b in positive}
    simple = tuple(tuple(map(int, a)) for a in positive if tuple(a) not in sums)
    # Replace the torus twist by one preserving the centralizer's positive roots.
    for _ in range(len(positive)+1):
        y = C @ h @ rho
        a = next((np.array(r) for r in simple if np.dot(r, y) < 0), None)
        if a is None:
            break
        h = reflection(a) @ h
    else:
        raise AssertionError("centralizer chamber reduction failed")
    c2 = 2**len(positive)
    c = c2 * bruhat_factor(simple, h.tobytes())
    assert (c & -c) == c2
    return c, c2

cover_order = 2**36 * prod(2**i - (-1)**i for i in (2, 5, 6, 8, 9, 12))
parabolic_order = 2**21 * 2**15 * prod(2**i - (-1)**i for i in range(2, 7))
assert cover_order % parabolic_order == 0
total, delta = Fraction(), Fraction()
missed = defaultdict(list)
for k, sample in ambient.items():
    c, c2 = centralizer(*sample)
    m = Fraction(c2*c2, c)
    assert cover_order % c == 0 and m == torus_mass[k], (k, c, m, torus_mass[k])
    total += m
    if k not in levi:
        delta += m
        missed[k[0], c].append(k[1])
assert total == 1
order = cover_order // 3
D = delta * order
assert D.denominator == 1
print("ambient classes, Levi classes, ambient classes hit:", len(ambient), nlevi, len(levi))
print("weight sum:", total, "; degree:", cover_order//parabolic_order)
print("Missed labels: (semisimple order d, cover centralizer order), multiplicity, alcove numerators in simple coroot basis (divide by d)")
for key, labels in sorted(missed.items()):
    print(key, len(labels), sorted(labels))
print("simple group order:", order, "; derangements:", D)
print("delta:", delta, "; delta - 89/325:", delta-Fraction(89,325))
```
