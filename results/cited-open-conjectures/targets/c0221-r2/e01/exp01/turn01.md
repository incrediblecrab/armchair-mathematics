```python
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix

r = (0, 1, 3, 6)
p = 65537

def comps(k, n=4):
    if n == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for tail in comps(k - i, n - 1):
                yield (i,) + tail

def stack(k, orders, q):
    cols = list(comps(k))
    idx = {b: i for i, b in enumerate(cols)}
    rows = []
    for s in orders:
        for a in comps(k - s):
            row = [0] * len(cols)
            for j in range(4):
                b = list(a)
                b[j] += s
                row[idx[tuple(b)]] = 1 + q * (r[j] + 7*a[j])
            rows.append(row)
    return rows

def exact_rank(A):
    return DomainMatrix.from_Matrix(Matrix(A)).convert_to(ZZ).rank()

def pivots(A):
    B = [[x % p for x in row] for row in A]
    ids = list(range(len(B)))
    cs = []
    for j in range(len(B[0])):
        h = len(cs)
        i = next((i for i in range(h, len(B)) if B[i][j]), None)
        if i is None:
            continue
        B[h], B[i] = B[i], B[h]
        ids[h], ids[i] = ids[i], ids[h]
        inv = pow(B[h][j], -1, p)
        for t in range(h+1, len(B)):
            f = B[t][j] * inv % p
            if f:
                for u in range(j, len(B[0])):
                    B[t][u] = (B[t][u] - f * B[h][u]) % p
        cs.append(j)
    return ids[:len(cs)], cs

def det_mod(A):
    B = [[x % p for x in row] for row in A]
    d = 1
    for j in range(len(B)):
        i = next((i for i in range(j, len(B)) if B[i][j]), None)
        if i is None:
            return 0
        if i != j:
            B[j], B[i] = B[i], B[j]
            d = -d
        d = d * B[j][j] % p
        inv = pow(B[j][j], -1, p)
        for i in range(j+1, len(B)):
            f = B[i][j] * inv % p
            if f:
                for t in range(j+1, len(B)):
                    B[i][t] = (B[i][t] - f * B[j][t]) % p
    return d % p

for k, target in [(5, 54), (6, 84)]:
    A = stack(k, (1, 2), 1)
    rs, cs = pivots(A)
    h = min(len(cs), target)
    rs, cs = sorted(rs[:h]), cs[:h]
    det = det_mod([[A[i][j] for j in cs] for i in rs])
    assert det != 0
    print("K, degree, shape:", k, sum(r)+7*k, (len(A),len(A[0])))
    print("q=1 exact rank:", exact_rank(A))
    print("minor order, determinant mod", p, ":", h, det)
    print("omitted rows (0-based):", sorted(set(range(len(A))) - set(rs)))
    print("omitted cols (0-based):", sorted(set(range(len(A[0]))) - set(cs)))
    C = stack(k, (1, 2, 3, 4), 0)
    print("classical exact rank, nullity:", (rc := exact_rank(C)), len(C[0])-rc)
```
