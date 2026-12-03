```python
from collections import Counter
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix, factorint
from sympy.matrices.normalforms import hermite_normal_form as hnf

I = np.eye(4, dtype=np.int64)
C = 2 * I.copy()
for i in (0, 2, 3):
    C[1, i] = C[i, 1] = -1
S = [I - I[:, i:i+1] @ C[i:i+1, :] for i in range(4)]
tau = I[:, [2, 1, 3, 0]]

def key(m):
    return tuple(map(int, m.flat))

def generate(gens):
    elements = [I]
    seen = {key(I)}
    for w in elements:
        for s in gens:
            v = w @ s
            if key(v) not in seen:
                seen.add(key(v))
                elements.append(v)
    return elements

W = generate(S)
V = generate([S[i] for i in (0, 2, 3)])
assert len(W) == 192 and len(V) == 8
winv = [np.array(Matrix(w).inv(), dtype=np.int64) for w in W]
levi = {key(v @ tau) for v in V}
seen, types, B = set(), [], []
for w in W:
    a = w @ tau
    if key(a) in seen:
        continue
    orbit = {key(u @ a @ v) for u, v in zip(W, winv)}
    inside = not orbit.isdisjoint(levi)
    if inside:
        B.extend(np.array(b, dtype=np.int64).reshape(4, 4) for b in sorted(orbit))
    types.append((a, len(orbit), inside))
    seen.update(orbit)
assert len(seen) == 192 and len(B) == 64
print("Weyl types (multiplicity, in Levi, characteristic polynomial):")
for a, n, inside in types:
    print(n, inside, Matrix(a).charpoly().as_expr().factor())

def ikey(h):
    return tuple(map(int, h))

def size(h):
    return int(h[0,0]*h[1,1]*h[2,2]*h[3,3])

def join(h, k):
    return hnf(h.row_join(k))

def uncovered(q, a):
    # A finite torus subgroup is represented by its annihilator lattice.
    # Intersection of subgroups adds the annihilator lattices.
    h = hnf(Matrix(q*a-I).T)
    unique = {}
    for b in B:
        k = join(h, Matrix(b-a).T)
        unique[ikey(k)] = k
    maximal = []
    for k in sorted(unique.values(), key=size, reverse=True):
        if not any(size(l) % size(k) == 0 and join(l, k) == k for l in maximal):
            maximal.append(k)
    coeff = {ikey(h): 1}
    matrices = {ikey(h): h}
    for k in maximal:
        new = Counter(coeff)
        for t, c in coeff.items():
            j = join(matrices[t], k)
            u = ikey(j)
            matrices[u] = j
            new[u] -= c
        coeff = {t: c for t, c in new.items() if c}
    count = sum(c*size(matrices[t]) for t, c in coeff.items())
    assert 0 <= count <= size(h)
    return count, size(h)

def small_torus(a):
    m = Matrix(2*a-I)
    d = abs(int(m.det()))
    adj = np.array(m.adjugate(), dtype=np.int64)
    points = [np.zeros(4, dtype=np.int64)]
    known = {tuple(points[0])}
    for x in points:
        for v in adj.T:
            y = (x+v) % d
            if tuple(y) not in known:
                known.add(tuple(y))
                points.append(y)
    assert len(points) == d
    return d, points

target = Fraction(89, 325)
results = {}
for q in range(2, 42):
    if len(factorint(q)) != 1:
        continue
    delta = Fraction()
    masses = Counter()
    for a, n, inside in types:
        d = abs(int(Matrix(q*a-I).det()))
        count, total = (0, d) if inside else uncovered(q, a)
        assert total == d
        delta += Fraction(n*count, 192*d)
        if q == 2:
            _, pts = small_torus(a)
            outside = [x for x in pts if all(np.any(((2*b-I) @ x) % d) for b in B)]
            assert len(outside) == count
            for x in outside:
                g = gcd(d, *map(int, x))
                order, y = d//g, x//g
                rep = min(tuple(map(int, (w @ y) % order)) for w in W)
                masses[order, rep] += Fraction(n, 192*d)
            print("q=2 type: multiplicity, torus size, outside =", n, d, count)
    G = q**12 * (q**8+q**4+1) * (q**6-1) * (q**2-1)
    D = delta*G
    assert D.denominator == 1
    results[q] = delta
    print("q =", q, "delta =", delta, "325D-89|G| =", 325*D-89*G, flush=True)
    if q == 2:
        assert sum(masses.values()) == delta
        print("degree =", (q+1)*(q**8+q**4+1), "|G| =", G, "D =", D)
        print("deranging semisimple orbits: order, numerator in coroot coordinates, full mass")
        for (order, rep), mass in sorted(masses.items()):
            print(order, rep, mass)
print("finite minimum:", min(results.items(), key=lambda pair: pair[1]))
print("strictly increasing in scanned prime powers:",
      all(x < y for x, y in zip(list(results.values()), list(results.values())[1:])))
print("q >= 43 supplied lower bound minus target:", Fraction(2,7)-target)
```
