```python
from collections import Counter, deque
from fractions import Fraction
from math import gcd, prod

import numpy as np
from sympy import Matrix

G = 2**36 * prod(2**d - 1 for d in (2, 5, 6, 8, 9, 12))
H = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
assert G == 64884736 * H and gcd(H, 31 * 73) == 1

I = np.eye(6, dtype=np.int16)
A = 2 * I
for i, j in [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]:
    A[i, j] = A[j, i] = -1
gens = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    gens.append(s)

def matrix(b):
    return np.frombuffer(b, dtype=np.int16).reshape(6, 6)

def orbit(seed, conjugate):
    seen = {seed}
    todo = deque([seed])
    while todo:
        w = matrix(todo.popleft())
        for s in gens:
            v = s @ w
            if conjugate:
                v = v @ s
            b = v.tobytes()
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen

remaining = orbit(I.tobytes(), False)
W = len(remaining)
assert W == 51840
types = 0
mass = Counter()
print("index:", G // H)
print("torus order | Weyl class size | prime | proportion of G", flush=True)
while remaining:
    seed = next(iter(remaining))
    cl = orbit(seed, True)
    assert cl <= remaining
    remaining -= cl
    types += 1
    t = abs(int(Matrix((2 * matrix(seed) - I).tolist()).det()))
    assert G % t == 0 and t % (31 * 73) != 0
    for p in (31, 73):
        if t % p == 0:
            assert t % (p*p) != 0
            # Maximal-torus averaging for a condition on the semisimple
            # part: Weyl class weight times the qualifying torus fraction.
            term = Fraction(len(cl), W) * Fraction(p - 1, p)
            mass[p] += term
            print(t, len(cl), p, term, flush=True)

assert types == 25
floor = sum(mass.values(), Fraction())
D0 = floor * G
assert D0.denominator == 1
print("mass of elements with order divisible by each prime:",
      {p: str(mass[p]) for p in (31, 73)})
print("certified derangement proportion >=", floor)
print("excess over target:", floor - Fraction(89, 325))
print("certified derangements:", D0)
print("325 * certified derangements - 89 * |G|:", 325 * D0 - 89 * G)
```
