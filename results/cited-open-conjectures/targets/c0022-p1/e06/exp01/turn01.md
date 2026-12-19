```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import numpy as np
import sympy as sp

Z = np.int64
b = [23, 22, 21, 20, 3, 2, 1, 0]
c = [0, 1, 2, 3, 20, 21, 22, 23]
a = [23 - x - y for x, y in zip(b, c)]
B = np.diag(a) + np.diag(b[:-1], 1) + np.diag(c[1:], -1)

# P[i][h,l] counts distance-i neighbors in factor shell l from shell h.
P = [np.eye(8, dtype=Z), B]
for i in range(1, 7):
    N = B @ P[i] - a[i] * P[i] - b[i-1] * P[i-1]
    assert np.all(N % c[i+1] == 0)
    P.append(N // c[i+1])
sizes = np.array([int(M[0].sum()) for M in P], dtype=Z)
assert sizes.tolist() == [1, 23, 253, 1771, 1771, 253, 23, 1]
assert all(np.all(M >= 0) and np.all(M.sum(axis=1) == k)
           for M, k in zip(P, sizes))

types = list(combinations_with_replacement(range(8), 2))
idx = {p: j for j, p in enumerate(types)}
rep = [8*x+y for x, y in types]
fold = np.zeros((64, 36), dtype=Z)
for x in range(8):
    for y in range(8):
        fold[8*x+y, idx[tuple(sorted((x, y)))]] = 1
weight = np.array([sizes[x]*sizes[y]*(1 + (x != y)) for x, y in types])
assert weight.sum() == 4096**2

T = {}
for x, y in types[1:]:
    M = np.kron(P[x], P[y])
    if x != y:
        M += np.kron(P[y], P[x])
    ordered = M @ fold
    Q = ordered[rep]
    assert np.array_equal(ordered, fold @ Q)
    assert np.all(Q.sum(axis=1) == weight[idx[x, y]])
    assert np.array_equal(weight[:, None]*Q, (weight[:, None]*Q).T)
    T[x, y] = Q

def shell_data(Q):
    dist = np.full(36, -1, dtype=int)
    dist[0] = 0
    frontier = dist == 0
    d = 0
    while True:
        frontier = (dist < 0) & ((Q @ frontier) > 0)
        if not frontier.any():
            break
        d += 1
        dist[frontier] = d
    if np.any(dist < 0):
        return None
    H = np.eye(d+1, dtype=Z)[dist]
    totals = Q @ H
    L = totals[[np.flatnonzero(dist == s)[0] for s in range(d+1)]]
    bad = np.any(totals != L[dist], axis=1)
    first_bad = int(dist[bad].min()) if bad.any() else None
    return d, dist, totals, L, first_bad

# Account for the known Cartesian failure once, checking its certificate.
cart = ((0, 1),)
d, dist, totals, _, fail = shell_data(T[0, 1])
back = tuple(int(totals[idx[p], 3]) for p in [(0, 4), (1, 3)])
assert d == 14 and fail == 4 and back == (20, 4)
print("Cartesian control: diameter", d, "first bad shell", fail,
      "backward counts at (0,4),(1,3)", back)

outcomes = Counter({(1, "nonuniform"): 1})
connected_d = Counter({14: 1})
deep_fail = Counter({4: 1})
regular = defaultdict(list)

for m in (1, 2, 3):
    for U in combinations(types[1:], m):
        if U == cart:
            continue
        Q = sum(T[p] for p in U)
        result = shell_data(Q)
        if result is None:
            outcomes[m, "disconnected"] += 1
            continue
        d, _, _, L, fail = result
        connected_d[d] += 1
        if fail is not None:
            outcomes[m, "nonuniform"] += 1
            if d >= 5:
                deep_fail[fail] += 1
            continue
        outcomes[m, "distance-regular"] += 1
        array = (tuple(map(int, L.diagonal(1))), tuple(map(int, L.diagonal(-1))))
        regular[array].append(U)

assert sum(outcomes.values()) == 7175
print("union size | disconnected | connected nonuniform | distance-regular")
for m in (1, 2, 3):
    print(m, *(outcomes[m, s] for s in ("disconnected", "nonuniform", "distance-regular")))
print("connected diameter histogram:", sorted(connected_d.items()))
print("connected nonuniform with d>=5, by first bad shell:", sorted(deep_fail.items()))
print("distinct distance-regular arrays:", len(regular))

witnesses = 0
for (bs, cs), unions in sorted(regular.items()):
    d, k = len(bs), bs[0]
    bb, cc = bs+(0,), (0,)+cs
    aa = tuple(k-x-y for x, y in zip(bb, cc))
    L = sp.Matrix(np.diag(aa) + np.diag(bs, 1) + np.diag(cs, -1))
    roots = L.charpoly().as_poly().ground_roots()
    assert len(roots) == d+1 and all(t.is_Integer and n == 1 for t, n in roots.items())
    ev = sorted(map(int, roots), reverse=True)
    assert ev[0] == k
    theta = ev[1]
    u = [F(1)]
    for s in range(d):
        prev = u[s-1] if s else 0
        u.append(((theta-aa[s])*u[s] - cc[s]*prev)/bb[s])
    assert (theta-aa[d])*u[d] == cc[d]*u[d-1]
    assert all(x > y for x, y in zip(u, u[1:]))
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1)}
    deltas = {i: tuple(i*i*(1-u[e])-e*e*(1-u[i]) for e in (d-1, d))
              for i in range(d//2+1, d-1)}
    hits = [i for i, pair in deltas.items() if min(pair) > 0]
    witnesses += len(unions)*bool(hits)
    print("array", (bs, cs), "unions", len(unions), "representative", unions[0],
          "theta1", theta, "scores", {i: str(v) for i, v in R.items()})
    if d >= 5:
        print("cosines", tuple(map(str, u)), "deltas",
              {i: tuple(map(str, pair)) for i, pair in deltas.items()},
              "strict witnesses", hits)
print("unions with a strict counterexample:", witnesses)
```
