```python
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod
import numpy as np
from sympy import Matrix, Rational

t = 4
lam, mu = (12, 9, 7, 5, 3, 1), (8, 1)
D = list(combinations_with_replacement(range(t), 4))
H = list(product(range(4), repeat=4))

@cache
def words(n):
    return np.array(list(combinations_with_replacement(range(t), n)), dtype=np.int8)

@cache
def compatible(a, b):
    # Lower row starts one column to the right of the upper row.
    return (words(a)[:, None, 1:b+1] <= words(b)[None, :, :]).all(axis=2).astype(np.int64)

@cache
def probe_dp(lengths):
    # Indexed by diagonal prefix; each vector is indexed by the last row word.
    n = lengths[-1]
    if len(lengths) == 1:
        arrivals = {(): np.ones(len(words(n)), dtype=np.int64)}
    else:
        C = compatible(lengths[-2], n)
        arrivals = {d: v @ C for d, v in probe_dp(lengths[:-1]).items()}
    return {d + (k,): v * (words(n)[:, 0] == k)
            for d, v in arrivals.items() for k in range(d[-1] if d else 0, t)}

def shifted(outer, inner=()):
    inner = inner + (0,) * (len(outer) - len(inner))
    return {(i, j) for i, (a, b) in enumerate(zip(outer, inner), 1)
            for j in range(i+b, i+a)}

P = shifted(lam, mu)
seam = {(i, i) for i in range(3, 7)}

def paths(dx, dy):
    return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0

def det(rows):
    return int(Matrix(rows).to_DM().det())

def ordinary_oracle(q):
    T = {(j+2, i+2) for i, j in shifted(q)}
    S = P | T
    assert P & T == seam
    for i, j in S:
        for v in ((i+1, j), (i, j+1)):
            if v in S:
                assert ((i, j) in P and v in P) or ((i, j) in T and v in T)
    n = max(i for i, j in S)
    outer, inner = [], []
    for i in range(1, n+1):
        row = sorted(j for r, j in S if r == i)
        assert row == list(range(row[0], row[-1]+1))
        outer.append(row[-1])
        inner.append(row[0]-1)
    assert all(v == sorted(v, reverse=True) for v in (outer, inner))
    # Ordinary skew determinant: starts (inner_i-i, i), ends (outer_j-j, t+j-1).
    count = det([[paths(outer[j]-inner[i]+i-j, t-1+j-i)
                  for j in range(n)] for i in range(n)])
    return count, outer, inner

A, rhs = [], []
for h in H:
    q = tuple(13 - 4*j + h[j] for j in range(4))
    # Even before imposing column inequalities, every DP sum fits in int64.
    assert prod(comb(n+t-1, t-1) for n in q) < 2**63
    row_counts = probe_dp(q)
    A.append([int(row_counts[d].sum()) for d in D])
    value, outer, inner = ordinary_oracle(q)
    rhs.append(value)
    if h == (0, 0, 0, 0):
        print("first probe: q, ordinary outer, ordinary inner, determinant", q, outer, inner, value)

# Greedy rational row elimination using primitive integer representatives.
basis, selected = {}, []
for i, row in enumerate(A):
    v = row[:]
    for j in sorted(basis):
        if v[j]:
            w = basis[j]
            g = gcd(w[j], v[j])
            a, b = w[j]//g, v[j]//g
            v = [a*x-b*y for x, y in zip(v, w)]
            g = gcd(*v)
            if g > 1:
                v = [x//g for x in v]
    pivot = next((j for j, x in enumerate(v) if x), None)
    if pivot is not None:
        basis[pivot] = v
        selected.append(i)
    if len(basis) == len(D):
        break
print("rational rank", len(basis), "independent probe indices (zero-based lex order of h)", selected)

ends = [(c, t+j-1) for j, c in enumerate(lam, 1)]
def starts(d):
    return [(8, 1), (1, 2)] + [(1, i+x) for i, x in enumerate(d, 3)]

minors = [det([[paths(X-x, Y-y) for X, Y in ends] for x, y in starts(d)]) for d in D]
def failures(x):
    return [(H[i], sum(a*b for a, b in zip(row, x))-rhs[i])
            for i, row in enumerate(A) if sum(a*b for a, b in zip(row, x)) != rhs[i]]

if len(basis) == len(D):
    B = Matrix([A[i] for i in selected]).to_DM()
    num, den = B.solve_den(Matrix([rhs[i] for i in selected]).to_DM())
    recovered = [Rational(int(v), int(den)) for v in num.to_Matrix()]
    print("selected determinant", B.det())
    print("nonzero residuals over all 256 equations", failures(recovered))
    print("recovered vector (lex order of weak d)", recovered)
    print("sum", sum(recovered), "all integral", all(x.q == 1 for x in recovered))
    print("mismatches (d, recovered, minor, starts, ends)",
          [(d, x, m, starts(d), ends) for d, x, m in zip(D, recovered, minors) if x != m])
else:
    print("free-minor equation failures", failures(minors))
    print("probe nullspace witness", list(Matrix([A[i] for i in selected]).nullspace()[0]))
```
