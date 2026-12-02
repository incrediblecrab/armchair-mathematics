```python
from functools import cache
from math import comb

T = [(r-j, j) for r in range(6) for j in range(min(r, 3)+1)] + [None]
rank = [sum(t) if t is not None else 6 for t in T]

@cache
def gaussian(q, m, k):
    if k == 0 or k == m:
        return 1
    return gaussian(q, m-1, k-1) + q**k * gaussian(q, m-1, k)

def compute(q, n):
    # Z_y[s,t] = y^d Z[s,t], with Z the aggregated zeta matrix.
    # K = (chi^rev)^sgn = Z_{-x}^{-1} Z_{-1}. Thus
    # ((Z_{-1} - x Z_{-x})/(1-x)) H* = Z_{-x}.
    # The matrix on the left has unit diagonal and off-diagonal entries
    # (-1)^d Z[s,t] (1+x+...+x^d). Solve only for the top column.
    H = [[0]*7 for _ in T]
    H[-1][0] = 1
    for s in reversed(range(len(T)-1)):
        i, j = T[s]
        H[s][6-rank[s]] = (-1)**(6-rank[s])
        for t in range(s+1, len(T)):
            if T[t] is None:
                count = 1
            else:
                k, l = T[t]
                if k < i or l < j:
                    continue
                count = gaussian(q, 6-i, k-i) * (comb(n-j, l-j) if l < 3 else 1)
            d = rank[t]-rank[s]
            w = (-1)**d * count
            for b, c in enumerate(H[t]):
                if c:
                    for e in range(min(d, 6-b)+1):
                        H[s][b+e] -= w*c
    h = H[0]
    assert h[6] == 0 and h[:6] == h[:6][::-1]
    A, B, C = h[0], h[1]-5*h[0], h[2]-3*h[1]+5*h[0]
    return A, B, C, B*B-4*A*C

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

# Each flag has Gaussian degree <= 5+4+3+2+1 = 15 (refine to
# unit PG rank increments), and chooses at most two uniform labels.
# Thus A,B,C have bidegree <= (15,2), and D has bidegree <= (30,4).
grid = [[compute(q,n) for n in range(4,9)] for q in range(2,33)]
print("types:", len(T), "  (A,B,C,D) at q=2,n=4:", grid[0][0])
check = compute(64, 4096)
for field, name in enumerate(("A","B","C","D")):
    by_q = [differences([p[field] for p in row]) for row in grid]
    # coeff[j][i] multiplies binom(q-2,i)*binom(n-4,j).
    coeff = [differences([r[j] for r in by_q]) for j in range(5)]
    assert sum(c*comb(62,i)*comb(4092,j)
               for j,row in enumerate(coeff) for i,c in enumerate(row)) == check[field]
    for j,row in enumerate(coeff):
        nz = [(i,c) for i,c in enumerate(row) if c]
        if nz:
            neg = [(i,c) for i,c in nz if c < 0]
            print(name, "n-index", j, "q-index range", (nz[0][0],nz[-1][0]),
                  "min nonzero", min(c for _,c in nz), "negative indices", [i for i,c in neg])
    if name == "D":
        print("D(q=2,n) in binom(n-4,j) basis:", [row[0] for row in coeff])
        print("global nonnegative-coefficient certificate:",
              all(c >= 0 for row in coeff for c in row) and coeff[0][0] > 0)
```
