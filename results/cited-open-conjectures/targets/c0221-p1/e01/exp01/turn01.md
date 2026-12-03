```python
import numpy as np
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

r = (0, 1, 2, 3)
p = 101

def comps(B):
    return [(a, b, c, B-a-b-c)
            for a in range(B+1)
            for b in range(B-a+1)
            for c in range(B-a-b+1)]

def stack(B, ks, q):
    cols = {b: i for i, b in enumerate(comps(B))}
    rows = [(k, a) for k in ks for a in comps(B-k)]
    A = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for i, (k, a) in enumerate(rows):
        for j in range(4):
            b = list(a)
            b[j] += k
            A[i, cols[tuple(b)]] = 1 + q*(r[j] + 4*a[j])
    return A

def eliminate(A):
    M = A.copy() % p
    ids = list(range(M.shape[0]))
    piv = []
    det = 1
    for j in range(M.shape[1]):
        t = len(piv)
        nz = np.flatnonzero(M[t:, j])
        if not len(nz):
            continue
        i = t + int(nz[0])
        if i != t:
            M[[t, i]] = M[[i, t]]
            ids[t], ids[i] = ids[i], ids[t]
            det = -det
        v = int(M[t, j])
        det = det*v % p
        factors = M[t+1:, j:j+1] * pow(v, -1, p) % p
        M[t+1:, j:] = (M[t+1:, j:] - factors*M[t, j:]) % p
        piv.append(j)
    return ids[:len(piv)], piv, det % p

for B, target in [(5, 54), (6, 84)]:
    C = stack(B, (1, 2, 3, 4), 0)
    A = stack(B, (1, 2), 1)
    print("B", B, "degree", 6+4*B)
    for label, M in [("classical", C), ("q=1", A)]:
        rank = DomainMatrix.from_Matrix(Matrix(M.tolist())).rank()
        print(label, "shape", M.shape, "rank over Q", rank,
              "nullity", M.shape[1]-rank)
    rows, cols, _ = eliminate(A)
    print("q=1 rank mod 101", len(cols))
    for size in sorted({len(cols), target}):
        if size > len(cols):
            continue
        R, S = sorted(rows[:size]), cols[:size]
        _, check, det = eliminate(A[np.ix_(R, S)])
        assert len(check) == size and det != 0
        print("minor size", size, "det mod 101", det,
              "omit rows", sorted(set(range(A.shape[0]))-set(R)),
              "omit cols", sorted(set(range(A.shape[1]))-set(S)))
```
