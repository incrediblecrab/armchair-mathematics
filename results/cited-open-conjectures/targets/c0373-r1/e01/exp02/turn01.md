```python
from math import comb, factorial
from itertools import groupby

N = K = 128
M = N + K - 1  # Each determinant step consumes one coefficient of precision.
B = [[comb(n, j) for j in range(n + 1)] for n in range(M + 1)]
B2 = [[v*v for v in row] for row in B]
W = [[v*v - (row[j-1]*v if j else 0) for j, v in enumerate(row)]
     for row in B]

# F_k(t) is Gessel's determinant at x=sqrt(t).
# F_{k-1} F_{k+1} = F_k (t F_k')' - t (F_k')^2.
# Store f[n] = (n!)^2 [t^n] F; W combines both products on the RHS.
prev = [1] + [0]*M
cur = [1]*(M+1)
U = [prev[:N+1], cur[:N+1]]
for k in range(1, K):
    nxt = []
    for n in range(len(cur)-1):
        rhs = sum(w*cur[j]*cur[n+1-j] for j, w in enumerate(W[n]))
        # Solve the product on the left using prev[0] = 1.
        nxt.append(rhs - sum(B2[n][j]*prev[j]*nxt[n-j]
                             for j in range(1, n+1)))
    U.append(nxt[:N+1])
    prev, cur = cur, nxt

assert all(U[2][n] == comb(2*n, n)//(n+1) for n in range(N+1))
rows = {}
for n in range(1, N+1):
    a = [U[k][n]-U[k-1][n] for k in range(1, n+1)]
    assert min(a) > 0 and a[0] == a[-1] == 1 and sum(a) == factorial(n)
    assert n == 1 or a[-2] == (n-1)**2
    rows[n] = a
assert rows[8] == [1, 1429, 14337, 17557, 6105, 841, 49, 1]

stops = []
for n, row in rows.items():
    a = [0, *row, 0]
    for r in range(13):
        squares = [x*x for x in a[1:-1]]
        products = [x*y for x, y in zip(a[:-2], a[2:])]
        if all(s >= 3*p for s, p in zip(squares, products)):
            stops.append(r)
            if n == N:
                floor_ratio, k = min((1000*s//p, k)
                                     for k, (s, p) in enumerate(zip(squares, products), 1)
                                     if p)
                print("n=128: stop order, floor(1000 * minimum ratio), "
                      "one minimizing index at this precision:", r, floor_ratio, k)
            break
        if r == 12:
            stops.append(None)
            break
        b = [s-p for s, p in zip(squares, products)]
        if min(b) < 0:
            k = next(i for i, x in enumerate(b, 1) if x < 0)
            print("FIRST NEGATIVE: n, order, k:", n, r+1, k)
            print("All negative indices at this order:", [i for i,x in enumerate(b,1) if x<0])
            triple = a[k-1:k+2]
            if max(x.bit_length() for x in triple) <= 6000:
                print("Preceding triple:", triple)
                print("Negative entry:", b[k-1])
            else:
                lo, hi = max(1, k-r-1), min(n, k+r+1)
                print("Exact reconstruction: base indices", lo, hi,
                      "with entries", row[lo-1:hi])
                print("Apply L", r, "times to obtain the triple centered at", k)
                s, p = squares[k-1], products[k-1]
                shift = max(0, p.bit_length()-64)
                while (s >> shift) == (p >> shift):
                    shift = max(0, shift-64)
                print("Exact separated bounds: shift, square >> shift, "
                      "neighbor product >> shift:", shift, s >> shift, p >> shift)
            break
        a = [0, *b, 0]
    else:
        raise AssertionError("missing row outcome")
    if len(stops) != n:
        break

print("Consecutive n ranges and first factor-3 order (None = positive/nonnegative "
      "through 12 but not certified):")
for order, group in groupby(enumerate(stops, 1), key=lambda item: item[1]):
    ns = [n for n, _ in group]
    print(ns[0], ns[-1], order)
```
