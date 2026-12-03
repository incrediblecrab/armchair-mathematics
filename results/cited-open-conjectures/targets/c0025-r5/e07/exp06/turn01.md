```python
from collections import Counter, deque
from fractions import Fraction
from itertools import permutations
from math import factorial, prod

import numpy as np
from sympy import Matrix, factorint

# The ordered opposite-pair stabilizer is the split P7 Levi, E6(2)
# (the split central torus has 2-1 rational points). Unordering doubles it.
G = 2**63 * prod(2**d - 1 for d in (2, 6, 8, 10, 12, 14, 18))
H = 2 * 2**36 * prod(2**d - 1 for d in (2, 5, 6, 8, 9, 12))
missing = sorted(set(map(int, factorint(G))) - set(map(int, factorint(H))))
print("G, H, degree, missing primes:", G, H, G // H, missing)

# Model E7 on the sum-zero hyperplane in R^8. Its roots are e_i-e_j
# and the half-integral vectors with four +1/2 and four -1/2 entries.
# Enumerate S8\W by sorting matrix rows; store 4w to stay integral.
def canonical(a):
    return tuple(sorted(map(tuple, a.tolist())))

h = np.array([1]*4 + [-1]*4, dtype=np.int16)
identity = canonical(4 * np.eye(8, dtype=np.int16))
todo = deque([identity])
seen = {identity}
while todo:
    a = np.array(todo.popleft(), dtype=np.int16)
    neighbors = [a[:, [*range(i), i+1, i, *range(i+2, 8)]] for i in range(7)]
    correction = np.outer(a @ h, h)
    assert not np.any(correction % 4)
    neighbors.append(a - correction // 4)
    for b in neighbors:
        k = canonical(b)
        if k not in seen:
            seen.add(k)
            todo.append(k)
assert len(seen) == 72

P = np.array(list(permutations(range(8))), dtype=np.intp)
parity = sum((P[:, i] > P[:, j]).astype(np.int16)
             for i in range(8) for j in range(i+1, 8))
signs = 1 - 2 * (parity % 2)
W = len(seen) * factorial(8)
hist = Counter()
for rep in sorted(seen):
    r = np.array(rep, dtype=np.int16)
    det4 = int(Matrix(rep).det())
    assert abs(det4) == 4**8
    sign = (det4 // 4**8) * signs
    a = r[P]
    a2 = a @ a
    t1 = a.trace(axis1=1, axis2=2)
    t2 = a2.trace(axis1=1, axis2=2)
    t3 = np.einsum("nij,nji->n", a2, a, dtype=np.int32)
    assert not (np.any(t1 % 4) or np.any(t2 % 16) or np.any(t3 % 64))
    p1, p2, p3 = t1//4 - 1, t2//16 - 1, t3//64 - 1

    # Newton identities on the reflection representation (remove the
    # fixed line). Orthogonality gives e_(7-k) = det(w) e_k.
    e2 = (p1*p1 - p2)//2
    e3 = (p1**3 - 3*p1*p2 + 2*p3)//6
    orders = 128 - 64*p1 + 32*e2 - 16*e3 + sign*(8*e3 - 4*e2 + 2*p1 - 1)
    assert orders.min() > 0 and orders.max() <= 3**7
    vals, counts = np.unique(orders, return_counts=True)
    hist.update(dict(zip(map(int, vals), map(int, counts))))
assert sum(hist.values()) == W == 2903040

# Exact maximal-torus averaging (the quokka-set formula): whether |g|
# has a missing odd prime factor depends only on the semisimple part.
# In a torus T the proportion avoiding all missing primes is 1/|T|_missing.
mass = Fraction()
rows = []
for t, multiplicity in sorted(hist.items()):
    rest = t
    for p in missing:
        while rest % p == 0:
            rest //= p
    if rest != t:
        contribution = Fraction(multiplicity * (t - rest), W * t)
        rows.append((t, multiplicity, t//rest, str(contribution)))
        mass += contribution

D0 = mass * G
assert D0.denominator == 1
print("(torus order, Weyl multiplicity, missing-prime part, G-mass):", rows)
print("certified derangement proportion >=", mass)
print("certified derangement count >=", int(D0))
print("325*D0 - 89*G =", 325*int(D0) - 89*G)
print("excluded by absent primes alone:", mass > Fraction(89, 325))
```
