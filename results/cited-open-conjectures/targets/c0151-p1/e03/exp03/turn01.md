```python
import sympy as S
from math import lcm

a, b = S.symbols("a b", positive=True)
x = S.symbols("x")
A = S.Matrix(15, 15, lambda i, j: int(4 <= (i-j) % 15 <= 11))
w = [a if i == 0 else b if i in (5, 10) else min(i, 15-i) for i in range(15)]
N = sum(w)
m = S.expand(sum(w[i]*w[j] for i in range(15) for j in range(i) if A[i,j]))
I = {1, 2, 3}
e = S.expand(sum(w[i]*w[j] for i in I for j in range(15) if A[i,j]))
parts = [(4,5,6,7), (8,9,10,11), (12,13,14,0)]
assert all(not A[i,j] for part in [I, *parts] for i in part for j in part)
D = S.expand(4*N**2 - 12*m - 6*e)
assert S.expand(D - 4*(a-b-5)**2 - 246*b - 1506) == 0
print("N, m, incident edge mass of I, D:", N, m, e, D)

Q = S.Rational
grid = {(Q(j,16)*Q(2)**k, Q(2)**k) for k in range(-2,18) for j in range(4,33)}
sample = (Q(65), Q(127,2))
grid.add(sample)
rows = []
filtered = [0, 0]
for av, bv in sorted(grid):
    h = lcm(int(av.q), int(bv.q))
    weights = [int(h*v) for v in [av,1,2,3,4,bv,6,7,7,6,bv,4,3,2,1]]
    n = sum(weights)
    edges = sum(weights[i]*weights[j] for i in range(15) for j in range(i) if A[i,j])
    if 54*edges <= 16*n*n:
        filtered[0] += 1
        continue
    if 40000*(n*n-3*edges) <= 3*n*n:
        filtered[1] += 1
        continue
    lo = hi = S.Integer(0)
    detail = []
    for sign, start in [(1,0), (-1,1)]:
        ids = range(start,8)
        block = S.Matrix([[weights[j]*(A[i,j] if j == 0 else A[i,j]+sign*A[i,15-j])
                           for j in ids] for i in ids])
        p = block.charpoly(x).as_poly()
        roots = p.intervals(inf=0, eps=Q(1,10**7))
        assert all(u > 0 for (u,v), mult in roots)
        assert sum(mult for _,mult in roots) == (4 if sign == 1 else 3)
        lo += sum(mult*u*u for (u,v),mult in roots)
        hi += sum(mult*v*v for (u,v),mult in roots)
        if (av,bv) == sample:
            detail.append([(S.floor(1000*u), S.ceiling(1000*v), mult)
                           for (u,v),mult in roots])
    L, U = 9*lo/(4*n*n), 9*hi/(4*n*n)
    rows.append((av,bv,L,U))
    assert U < 1
    if (av,bv) == sample:
        print("sample a,b,h,n,m:", av,bv,h,n,edges)
        print("1000 * positive roots, outward integer endpoints and multiplicities:", detail)
        print("10^6 * R, outward endpoints:", S.floor(10**6*L), S.ceiling(10**6*U))
print("total, density-filtered, near-Turan-filtered, root-isolated:", len(grid), *filtered, len(rows))
winner = max(rows, key=lambda row: row[2])
print("largest on isolated grid: a,b, outward endpoints for 10^9 * R, unique certified:",
      *winner[:2], S.floor(10**9*winner[2]), S.ceiling(10**9*winner[3]),
      all(row == winner or row[3] < winner[2] for row in rows))
```
