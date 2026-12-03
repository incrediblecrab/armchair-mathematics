```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

# Column coroot coordinates; Bourbaki numbering, with P1 deleting node 1.
I = np.eye(6, dtype=np.int32)
A = 2 * I
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def enumerate_classes(gens):
    mats, words, index = [I], [""], {I.tobytes(): 0}
    for i, w in enumerate(mats):
        for j in gens:
            y = w @ S[j]
            key = y.tobytes()
            if key not in index:
                index[key] = len(mats)
                mats.append(y)
                words.append(words[i] + str(j+1))
    seen = set()
    rows = []
    for i, w in enumerate(mats):
        if i in seen:
            continue
        orbit = [i]
        seen.add(i)
        for k in orbit:
            for j in gens:
                h = index[(S[j] @ mats[k] @ S[j]).tobytes()]
                if h not in seen:
                    seen.add(h)
                    orbit.append(h)
        c, rem = divmod(len(mats), len(orbit))
        assert not rem
        rows.append((i, words[i] or "id", c))
    return np.stack(mats), index, rows

W, index, wc = enumerate_classes(range(6))
V, _, vc = enumerate_classes(range(1, 6))
assert (len(W), len(V), len(wc)) == (51840, 1920, 25)

@lru_cache(None)
def torus(i):
    M = sp.Matrix((2 * W[i] - I).tolist())
    smith = smith_normal_form(M, domain=sp.ZZ)
    factors = [abs(int(smith[j, j])) for j in range(6)]
    d = factors[-1]
    # The columns of M^{-1} generate M^{-1} Z^6 / Z^6.
    B = d * M.inv()
    assert all(t.is_Integer for t in B)
    cols = [tuple(int(t) % d for t in B.col(j)) for j in range(6)]
    zero = (0,) * 6
    points, seen = [zero], {zero}
    for x in points:
        for v in cols:
            y = tuple((a+b) % d for a, b in zip(x, v))
            if y not in seen:
                seen.add(y)
                points.append(y)
    assert len(points) == prod(factors) == abs(int(M.det()))
    assert not np.any((np.array(points) @ np.array(M.tolist(), dtype=np.int64).T) % d)
    keys = set()
    for x in points:
        g = gcd(d, *x)
        e = d // g
        keys.add((e, sum((t//g) * e**j for j, t in enumerate(x))))
    assert len(keys) == len(points)
    return keys

WT = [torus(i) for i, _, _ in wc]
VT = [torus(index[V[i].tobytes()]) for i, _, _ in vc]

# Compare points even across different tori by their full W-orbits.
by_den = defaultdict(set)
for e, k in set().union(*WT, *VT):
    by_den[e].add(k)
label, orders = {}, []
for e, todo in sorted(by_den.items()):
    assert e**6 < 2**63
    powers = np.array([e**j for j in range(6)], dtype=np.int64)
    while todo:
        k = min(todo)
        x = (k // powers) % e
        codes = ((W @ x) % e) @ powers
        hits = todo.intersection(map(int, np.unique(codes)))
        assert k in hits
        for h in hits:
            label[e, h] = len(orders)
        orders.append(e)
        todo.difference_update(hits)

marked = {label[key] for T in VT for key in T}
balance = [Fraction(0) for _ in orders]
delta = Fraction(0)
rows = []
for (_, word, c), T in zip(wc, WT):
    counts = Counter(label[key] for key in T)
    for h, n in counts.items():
        balance[h] += Fraction(n, c)
    b = sum(n for h, n in counts.items() if h not in marked)
    rows.append((word, c, len(T), b))
    delta += Fraction(b, c * len(T))
assert len(orders) == 64 and all(t == 1 for t in balance)
assert sum(Fraction(1, c) for _, _, c in wc) == 1
assert any((c, t, b) == (9, 73, 72) for _, c, t, b in rows)
assert any(c == 12 and t == 91 and b >= 84 for _, c, t, b in rows)

G = 2**36 * prod(2**d - 1 for d in (2, 5, 6, 8, 9, 12))
P = 2**36 * prod(2**d - 1 for d in (2, 4, 5, 6, 8))
assert G == 139503 * P and (G * delta).denominator == 1
print("W and V class counts:", len(wc), len(vc))
print("semisimple orbits: total, marked, unmarked:", len(orders), len(marked), len(orders)-len(marked))
print("unmarked semisimple orbits by element order:",
      sorted(Counter(e for h, e in enumerate(orders) if h not in marked).items()))
print("word (s_i multiplied left to right), |C_W(w)|, |T_w|, b_w")
for row in rows:
    print(*row)
print("|G|, degree, derangements:", G, G//P, G*delta)
print("delta:", delta, "decimal:", float(delta))
print("delta - 89/325:", delta - Fraction(89, 325))
```
