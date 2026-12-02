```python
from itertools import permutations, product
from math import comb, factorial, prod
from fractions import Fraction
from functools import cache
import numpy as np

perms = list(permutations(range(4)))
sign = {p: (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
        for p in perms}
identity = (0, 1, 2, 3)

# Exact formal cancellation, before setting a=b or extracting a coefficient.
# z_m = forward difference of order m of log P_N(1;a,b), with a,b held fixed.
# By Newton's shift identity, each permutation product divided by the
# diagonal product is exp(sum_m M[p,m]*z_m), exactly. Orders 0,1 cancel.
orders = range(2, 7)
M = {p: tuple(sum(comb(i+p[i], m) - comb(2*i, m) for i in range(4))
              for m in orders) for p in perms}
jet = {}
for alpha in product(*(range(1 + 7//(m-1)) for m in orders)):
    w = sum((m-1)*k for m, k in zip(orders, alpha))
    if w > 7:
        continue
    numerator = sum(sign[p]*prod(t**k for t, k in zip(M[p], alpha)) for p in perms)
    if numerator:
        jet[alpha] = Fraction(numerator, prod(factorial(k) for k in alpha))
print("Nonzero determinant/diagonal jet through weight 7; exponents of z_2,...,z_6:")
for alpha, c in sorted(jet.items()):
    print(alpha, c)
low = {a: c for a, c in jet.items() if sum((m-1)*k for m, k in zip(orders, a)) <= 6}
assert low == {(6, 0, 0, 0, 0): 12}
print("Leading multiplier at balanced tilt:", 12*Fraction(3, 4)**6, flush=True)

def extract(N):
    unit = np.zeros((N+1, N+1), dtype=object)
    unit[0, 0] = 1

    def append_factors(A, s):
        n = N+s
        for h in range(1, n):
            B = A.copy()
            B[1:, :] += h*A[:-1, :]
            B[:, 1:] += (n-h)*A[:, :-1]
            A = B
        return A

    @cache
    def single(s):
        return append_factors(unit, s)

    @cache
    def pair(s, t):
        return append_factors(single(s), t)

    @cache
    def coefficient(left, right):
        # Complementary exponents sum to (N,N); no other coefficients enter.
        return int(np.sum(pair(*left)*pair(*right)[::-1, ::-1]))

    values = {}
    for p in perms:
        s = tuple(i+p[i] for i in range(4))
        left, right = sorted((tuple(sorted(s[:2])), tuple(sorted(s[2:]))))
        values[p] = coefficient(left, right)
    E = sum(values[p] for p in perms if sign[p] == 1)
    O = sum(values[p] for p in perms if sign[p] == -1)
    T = values[identity]
    pair.cache_clear()
    single.cache_clear()
    return E, O, T

S = 10**9
print("Large-N columns: N, floor(10^9*N^6*(E-O)/T), floor(10^9*E/T), floor(10^9*O/T)")
for N in (0, 1, 2, 3, 4, 8, 16, 32, 64, 96, 128):
    E, O, T = extract(N)
    D = E-O
    if N <= 4 or D <= 0:
        print("Exact N,E,O,T,E-O:", N, E, O, T, D, flush=True)
    else:
        print(N, S*N**6*D//T, S*E//T, S*O//T, flush=True)
    if D < 0:
        print("Negative certificate: rows", identity, "columns", tuple(N+i for i in identity),
              "exponents (x,a,b)", (2*N+12, N, N), "coefficient", D, flush=True)
        break
```
