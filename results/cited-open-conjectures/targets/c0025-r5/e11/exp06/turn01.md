```python
from collections import Counter
from fractions import Fraction
from math import gcd, prod
import numpy as np
import sympy as sp

# Simple reflections on the E6 root lattice, with diagram 0-1-2-3-4 and 2-5.
I = np.eye(6, dtype=np.int64)
A = 2 * I
for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]:
    A[i, j] = A[j, i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def matrix(key):
    return np.frombuffer(key, dtype=np.int64).reshape(6, 6)

def orbit(start, step):
    seen = {start}
    todo = [start]
    while todo:
        m = matrix(todo.pop())
        for s in S:
            k = step(m, s).tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return seen

W = orbit(I.tobytes(), lambda m, s: m @ s)
N = len(W)
assert N == 51840
diagram = I[[4, 3, 2, 1, 0, 5]]
assert (-diagram).tobytes() in W  # Thus W*diagram = -W.

x = sp.Symbol("x")
phi = {i: sp.Poly(sp.cyclotomic_poly(i, x), x) for i in range(1, 37)}
index = {f: i for i, f in phi.items()}
hist = {1: Counter(), -1: Counter()}
remaining = W.copy()
while remaining:
    k = next(iter(remaining))
    cls = orbit(k, lambda m, s: s @ m @ s)
    assert cls <= remaining
    remaining -= cls
    for sign in (1, -1):
        cp = sp.Poly(sp.Matrix((sign * matrix(k)).tolist()).charpoly(x).as_expr(), x)
        unit, factors = cp.factor_list()
        assert unit == 1
        spec = tuple(sorted(index[f] for f, exp in factors for _ in range(exp)))
        hist[sign][spec] += len(cls)

q = 2
H = q**24 * prod(q**i - 1 for i in (2, 6, 8, 12))
for sign, targets in [(1, (5, 9)), (-1, (10, 18))]:
    h = hist[sign]
    assert sum(h.values()) == N
    print("\n", "split" if sign == 1 else "twisted")
    print("All cyclotomic indices:", sorted({i for spec in h for i in spec}))
    central = gcd(3, q - sign)
    G = q**36 * prod(q**i - sign**i for i in (2, 5, 6, 8, 9, 12)) // central
    mass = Fraction()
    for e in targets:
        rows = sorted((spec, n) for spec, n in h.items() if e in spec)
        weight = Fraction(sum(n for _, n in rows), N)
        print("index", e, "Weyl rows (cyclotomic indices, count):", rows, "weight:", weight)
        assert all(spec.count(e) == 1 and not set(targets).difference([e]).intersection(spec)
                   for spec, _ in rows)
        primes = [int(p) for p in sp.factorint(int(phi[e].eval(q))) if sp.n_order(q, p) == e]
        p, = primes
        assert H % p and central % p
        contribution = Fraction()
        for spec, n in h.items():
            T = prod(int(phi[i].eval(q)) for i in spec)
            assert (T % p == 0) == (e in spec)
            part = 1
            while T % p == 0:
                T //= p
                part *= p
            contribution += Fraction(n, N) * Fraction(part - 1, part)
        print("q=2 primitive prime:", p, "exact order-divisible mass:", contribution)
        mass += contribution
    D = mass * G
    assert D.denominator == 1 and G % H == 0
    print("q=2 degree:", G // H, "|G|:", G, "certified derangements:", D,
          "subset fraction:", mass, "325D-89|G|:", 325 * D - 89 * G)

floor = Fraction(10, 11 * 5) + Fraction(18, 19 * 9)
print("\nUniform floor:", floor, "margin above target:", floor - Fraction(89, 325))
```
