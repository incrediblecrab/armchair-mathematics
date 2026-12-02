```python
from collections import defaultdict
from functools import cache
import numpy as np

def J(*children, mark=False):
    return tuple((mark, child) for child in children)

@cache
def end_path(n):
    return () if n == 1 else J(end_path(n - 1))

def rootings(n):
    return end_path(n), J(end_path(1), end_path(n - 2))

def switch(A, C, mark=False):
    return tuple(J(J(A[0], C[i], mark=mark),
                   J(A[1], C[1-i], mark=mark)) for i in (0, 1))

A = switch(rootings(3), rootings(4), mark=True)
C = switch(rootings(5), rootings(6), mark=True)
T = switch(A, C)

@cache
def size(t):
    return 1 + sum(size(v) for _, v in t)

@cache
def marks(t):
    return sum(m + marks(v) for m, v in t)

@cache
def shape(t):
    return tuple(sorted(shape(v) for _, v in t))

assert all(size(t) == 87 and marks(t) == 16 for t in T)
assert all([size(v) for _, v in t] == [43, 43] for t in T)
assert shape(T[0]) != shape(T[1])  # Each displayed root is the unique centroid.

p = 998244353
def marked_test(q):
    inv = [0] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 88)]

    def L(b):
        s = defaultdict(int)
        for (j, k), x in b.items():
            s[k] += x * inv[j]
        return {k: x % p for k, x in s.items()}

    @cache
    def message(t):
        b = {(1, 0): 1}  # Keys are (z-degree, u-degree).
        for marked, child in t:
            d = message(child)
            factor = {(0, k): x for k, x in L(d).items()}
            factor.update({(j, k + int(marked)): -x for (j, k), x in d.items()})
            product = defaultdict(int)
            for (j, k), x in b.items():
                for (h, r), y in factor.items():
                    product[j+h, k+r] += x*y
            b = {a: x % p for a, x in product.items() if x % p}
        return b

    b0, b1 = map(message, T)
    s0, s1 = L(b0), L(b1)
    first_b = min((k for j, k in b0.keys() | b1.keys()
                   if b0.get((j, k), 0) != b1.get((j, k), 0)), default=None)
    delta = [(s0.get(k, 0) - s1.get(k, 0)) % p for k in range(17)]
    print("q =", q, "first differing u-degree in full root messages:", first_b)
    print("L difference coefficients [u^0..u^4]:", delta[:5])
    print("at u=1: L(T0), L(T1), difference:",
          sum(s0.values()) % p, sum(s1.values()) % p, sum(delta) % p)

for q in (3, 243):
    marked_test(q)

# Independent integer certificate directly from proper colorings:
# weight <= K cannot involve any color greater than K.
K = 90
@cache
def coloring_counts(t):
    children = [coloring_counts(v) for _, v in t]
    by_color = np.zeros((K+1, K+1), dtype=object)
    for c in range(K+1):
        length = K+1-c
        poly = np.array([1], dtype=object)
        for rows, total in children:
            allowed = total[:length] - rows[c, :length]
            poly = np.convolve(poly, allowed)[:length]
        by_color[c, c:c+len(poly)] = poly
    return by_color, by_color.sum(axis=0)

a, b = [coloring_counts(t)[1] for t in T]
print("minimum (weight, count) per tree:",
      [next((i, x) for i, x in enumerate(v) if x) for v in (a, b)])
print("first unequal integer stable coefficient (weight, T0, T1):",
      next(((i, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y), None))
```
