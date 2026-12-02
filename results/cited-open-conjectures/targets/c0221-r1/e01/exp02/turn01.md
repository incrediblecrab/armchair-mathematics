```python
from functools import cache
from itertools import product
from math import gcd, lcm
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def box(t):
    return product(*(range(x + 1) for x in t))

def sub(t, u):
    return tuple(x - y for x, y in zip(t, u))

@cache
def diagrams(t):
    if sum(t) < 5:
        return ()
    def generate(rem, prev, k):
        if k == 1:
            if rem > prev:
                yield (rem,)
            return
        for u in box(rem):
            if u > prev:
                for tail in generate(sub(rem, u), u, k - 1):
                    yield (u,) + tail
    return tuple(generate(t, (-1, -1, -1), 5))

def matrices(t):
    src = diagrams(t)
    orders = [d for d in box(t) if 1 <= sum(d) <= 5]
    rows = [(d, U) for d in orders for U in diagrams(sub(t, d))]
    idx = {label: i for i, label in enumerate(rows)}
    const, linear = {}, {}
    for j, S in enumerate(src):
        for d in orders:
            for k, u in enumerate(S):
                v = sub(u, d)
                if min(v) < 0 or v in S:
                    continue
                sign = (-1) ** sum(x > v for x in S[:k])
                U = tuple(sorted(S[:k] + (v,) + S[k+1:]))
                key = (idx[d, U], j)
                const[key] = const.get(key, 0) + sign
                linear[key] = linear.get(key, 0) + sign * sum(v)
    def matrix(entries):
        M = sp.SparseMatrix(len(rows), len(src), entries)
        return DomainMatrix.from_Matrix(M).to_sparse().convert_to(sp.QQ)
    return src, rows, matrix(const), matrix(linear)

def primitive(row):
    denom = lcm(*(int(x.as_numer_denom()[1]) for x in row))
    vals = [int(x * denom) for x in row]
    divisor = gcd(*vals)
    if next(x for x in vals if x) < 0:
        divisor = -divisor
    return [x // divisor for x in vals]

best = None
print("degree sources target_rows rank_A0 right_nullity left_nullity "
      "rank_A1_on_kernel obstruction_rank", flush=True)
for total in range(5, 9):
    for a in range(1, total - 1):
        for b in range(1, a + 1):
            c = total - a - b
            if not 1 <= c <= b:
                continue
            t = (a, b, c)
            src, rows, A, E = matrices(t)
            R = A.nullspace()              # basis vectors are rows
            L = A.transpose().nullspace()
            assert (A * R.transpose()).is_zero_matrix and (L * A).is_zero_matrix
            rank0 = len(src) - R.shape[0]
            assert rank0 == len(rows) - L.shape[0]
            images = E * R.transpose()
            pairings = L * images
            print(t, len(src), len(rows), rank0, R.shape[0], L.shape[0],
                  images.rank(), pairings.rank(), flush=True)
            if not pairings.is_zero_matrix:
                rm, lm = R.to_Matrix(), L.to_Matrix()
                rs = [sum(x != 0 for x in rm.row(j)) for j in range(rm.rows)]
                ls = [sum(x != 0 for x in lm.row(i)) for i in range(lm.rows)]
                i, j = min(pairings.to_dok(), key=lambda ij: (
                    ls[ij[0]] + rs[ij[1]], ij))
                score = (ls[i] + rs[j], total, t)
                if best is None or score < best[0]:
                    v, w = primitive(rm.row(j)), primitive(lm.row(i))
                    V, W = sp.Matrix(v), sp.Matrix(w)
                    assert A.to_Matrix() * V == sp.zeros(len(rows), 1)
                    assert W.T * A.to_Matrix() == sp.zeros(1, len(src))
                    value = (W.T * E.to_Matrix() * V)[0]
                    assert value != 0
                    best = (score, t, [(S, x) for S, x in zip(src, v) if x],
                            [(label, x) for label, x in zip(rows, w) if x], value)

if best is None:
    print("All rational obstruction pairings vanish.")
else:
    _, t, v, w, value = best
    print("Certified degree:", t)
    print("v as (sorted source diagram, coefficient):", v)
    print("w as ((operator multiindex, sorted target diagram), coefficient):", w)
    print("A0*v = 0; w^T*A0 = 0; w^T*A1*v =", value)
```
