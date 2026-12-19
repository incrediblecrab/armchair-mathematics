```python
import sympy as S
from math import lcm

a, b, x = S.symbols("a b x")
A = [[int(4 <= (i-j) % 15 <= 11) for j in range(15)] for i in range(15)]
E = [(i,j) for i in range(15) for j in range(i) if A[i][j]]
w = [a,1,2,3,4,b,6,7,7,6,b,4,3,2,1]
N = sum(w)
m = S.expand(sum(w[i]*w[j] for i,j in E))
I = {1,2,3}
parts = [I, {4,5,6,7}, {8,9,10,11}, {12,13,14,0}]
assert set.union(*parts) == set(range(15))
assert all(not A[i][j] for part in parts for i in part for j in part)
e = S.expand(sum(w[i]*w[j] for i,j in E if i in I or j in I))
# G-I is 3-colorable: interlacing and Ando-Lin give s^- >= 2(m-e)/3.
# Therefore 4*N^2 - 9*s^+ >= D (before scaling by h^2).
D = S.expand(4*N**2 - 12*m - 6*e)
assert S.expand(D - 4*(a-b-5)**2 - 246*b - 1506) == 0
print("N, m, e, D:", N, m, e, D, flush=True)

Q = S.Rational
grid = {(Q(j,16)*Q(2)**k, Q(2)**k) for k in range(-2,18) for j in range(4,33)}
sample = (Q(65), Q(127,2))
grid.add(sample)
rows = []
filtered = [0,0]
for av,bv in sorted(grid):
    h = lcm(int(av.q), int(bv.q))
    weights = [int(h*v) for v in [av,1,2,3,4,bv,6,7,7,6,bv,4,3,2,1]]
    n = sum(weights)
    edges = sum(weights[i]*weights[j] for i,j in E)
    if 54*edges <= 16*n*n:
        filtered[0] += 1
        continue
    if 40000*(n*n-3*edges) <= 3*n*n:
        filtered[1] += 1
        continue
    lo = hi = S.Integer(0)
    detail = []
    for sign,start in [(1,0), (-1,1)]:
        ids = range(start,8)
        block = S.Matrix([[weights[j]*(A[i][j] if j == 0 else A[i][j]+sign*A[i][15-j])
                           for j in ids] for i in ids])
        roots = block.charpoly(x).as_poly().intervals(inf=0, eps=Q(1,10**7))
        assert all(u > 0 for (u,v),mult in roots)
        assert sum(mult for _,mult in roots) == (4 if sign == 1 else 3)
        lo += sum(mult*u*u for (u,v),mult in roots)
        hi += sum(mult*v*v for (u,v),mult in roots)
        if (av,bv) == sample:
            detail.append([(S.floor(1000*u), S.ceiling(1000*v), mult)
                           for (u,v),mult in roots])
    L,U = 9*lo/(4*n*n), 9*hi/(4*n*n)
    assert U < 1
    rows.append((av,bv,L,U))
    if (av,bv) == sample:
        print("sample a,b,h,n,m:", av,bv,h,n,edges)
        print("1000 * positive roots, outward endpoints and multiplicities:", detail)
        print("10^6 * R, outward endpoints:", S.floor(10**6*L), S.ceiling(10**6*U))
print("total, density-filtered, near-Turan-filtered, root-isolated:", len(grid), *filtered, len(rows))
winner = max(rows, key=lambda row: row[2])
print("largest on isolated grid: a,b, outward endpoints for 10^9 * R, unique certified:",
      *winner[:2], S.floor(10**9*winner[2]), S.ceiling(10**9*winner[3]),
      all(row == winner or row[3] < winner[2] for row in rows))
```
