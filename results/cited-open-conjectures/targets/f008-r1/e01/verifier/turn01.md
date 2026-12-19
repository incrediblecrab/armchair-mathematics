```python
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from math import gcd

V = range(8)
seed = ((0, 4), (1, 3), (1, 4), (4, 6), (0, 6))
targets = ((2, 7), (3, 5))
edges = {(i, i + 1) for i in range(7)} | {(0, 7)}
diagonals = set(combinations(V, 2)) - edges

def cross(x, y):
    i, j = x
    k, l = y
    return i < k < j < l or k < i < l < j

def triangulation(T):
    return (len(set(T)) == 5 and set(T) <= diagonals
            and not any(cross(x, y) for x, y in combinations(T, 2)))

assert triangulation(seed)
T = list(targets)
for e in sorted(diagonals - set(T)):
    if not any(cross(e, t) for t in T):
        T.append(e)
assert triangulation(T)
print("Common A5 cluster:", T)

zero = (0,) * 5
one = Counter({zero: 1})
units = {e: tuple(int(j == i) for j in range(5)) for i, e in enumerate(seed)}

def mul(P, Q):
    R = Counter()
    for u, m in P.items():
        for v, n in Q.items():
            R[tuple(i + j for i, j in zip(u, v))] += m * n
    return R

@cache
def diagonal(e):
    if e in edges:
        return one
    if e in units:
        return Counter({units[e]: 1})
    # Coefficient-free Ptolemy exchange: p_ik p_jl = p_ij p_kl + p_il p_jk.
    h = next(h for h in seed if cross(e, h))
    i, j, k, l = sorted(e + h)
    numerator = (mul(diagonal((i, j)), diagonal((k, l))) +
                 mul(diagonal((i, l)), diagonal((j, k))))
    return Counter({tuple(a - b for a, b in zip(u, units[h])): n
                    for u, n in numerator.items()})

P, Q = map(diagonal, targets)
print("p27 Laurent terms:", sorted(P.items()))
print("p35 Laurent terms:", sorted(Q.items()))
M = P
for _ in range(24):
    M = mul(M, Q)

row = [M[-8, 7, c, -16, 7] for c in (-9, -8, -7)]
g = reduce(gcd, row)
print("Row:", row, "common factor:", g, "primitive row:", [n // g for n in row] if g else row)
print("middle^2 - left*right:", row[1]**2 - row[0]*row[2])
```
