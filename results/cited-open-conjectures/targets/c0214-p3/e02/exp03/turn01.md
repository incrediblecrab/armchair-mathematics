```python
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

import numpy as np
from sympy import Poly, QQ, Rational, symbols

def row_counter(k):
    @cache
    def tuples(r):
        return np.array(list(combinations_with_replacement(range(k), r)),
                        dtype=np.int16).reshape(-1, r)

    @cache
    def lookup(j):
        return np.array([comb(v + j, j + 1) for v in range(k)], dtype=np.int64)

    @cache
    def projection(r, offset, s):
        a = tuples(r)
        return sum(lookup(j)[a[:, offset+j]] for j in range(s))

    @cache
    def prefix_steps(s):
        a = tuples(s)
        ids = projection(s, 0, s)
        steps = []
        # Raise coordinates from right to left to stay in the sorted simplex.
        for j in reversed(range(s)):
            valid = a[:, j] > (a[:, j-1] if j else -1)
            for v in range(1, k):
                dest = ids[valid & (a[:, j] == v)]
                steps.append((dest, dest - comb(v+j-1, j)))
        return steps

    def count(rows):
        l, h = rows[0]
        f = np.ones(len(tuples(h-l+1)), dtype=object)
        for L, H in rows[1:]:
            left, right = max(l, L), min(h, H)
            s = right-left+1
            assert s > 0
            marginal = np.zeros(len(tuples(s)), dtype=object)
            np.add.at(marginal, projection(h-l+1, left-l, s), f)
            for dest, src in prefix_steps(s):
                marginal[dest] += marginal[src]
            f = marginal[projection(H-L+1, left-L, s)]
            l, h = L, H
        return int(sum(f))
    return count

def band(m, w):
    return [(max(i, 2*m-i), 2*m+w-1-i)
            for i in range(1, (2*m+w-1)//2+1)]

cases = {}
for m in (5, 6, 7):
    for w in (5, 6):
        rows = band(m, w)
        d = sum(h-l+1 for l, h in rows)
        cases[m, w] = (rows, d, (d-w)//2+1, [])

for k in range(1, max(N for _, _, N, _ in cases.values())+2):
    count = row_counter(k)
    if k <= 4:
        for n in range(1, 6):
            control = prod(Rational(k+i+j-2, i+j-1)
                           for i in range(1, n+1) for j in range(i, n+1))
            assert count([(i, n) for i in range(1, n+1)]) == control
    for rows, d, N, values in cases.values():
        if k <= N+1:
            values.append(count(rows))

t = symbols("t")
T = Poly(t, t, domain=QQ)
one = Poly(1, t, domain=QQ)
for (m, w), (rows, d, N, values) in cases.items():
    odd = (d-w) % 2
    pref = prod((T+i for i in range(w)), start=one)
    if odd:
        pref *= 2*T+w-1
    x = [k*(k+w-1) for k in range(1, N+1)]
    y = [Rational(values[k-1], pref.eval(k)) for k in range(1, N+1)]
    R, basis = 0*one, one
    for i in range(N):
        R += basis*y[0]
        basis *= T-x[i]
        y = [(y[j+1]-y[j])/(x[j+i+1]-x[j]) for j in range(len(y)-1)]
    omega = pref*R.compose(T*(T+w-1))
    assert omega.degree() == d and omega.nth(0) == 0
    assert all(omega.eval(k) == v for k, v in enumerate(values, 1))  # includes holdout
    coeff = [omega.nth(j) for j in range(1, d+1)]
    assert all((c*factorial(d)).is_Integer for c in coeff)
    neg = [(j, c) for j, c in enumerate(coeff, 1) if c < 0]
    print(f"m={m} w={w} d={d} Omega(2)={values[1]} [t]Omega={coeff[0]} "
          f"positive={sum(1 for c in coeff if c > 0)}/{d} negative={neg} "
          f"R(u)_positive={sum(1 for c in R.all_coeffs() if c > 0)}/{N}",
          flush=True)
    if neg:
        print("rows (inclusive shifted columns):", rows)
        print("Omega(1),...,Omega(N), then holdout:", values)
```
