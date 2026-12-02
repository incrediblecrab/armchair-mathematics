```python
from math import comb, factorial
from itertools import groupby

N = 150
fac = [factorial(n) for n in range(N + 1)]
choose2 = [[comb(n, j)**2 for j in range(n + 1)] for n in range(N + 1)]

def exact_div(x, y):
    q, r = divmod(x, y)
    assert r == 0
    return q

# Bornemann (35): t[j] = 4**j * (j!)**2 * a_j.
def cumulative(k):
    t = [0] * (N + 2)
    t[k + 1] = k + 1
    for j in range(k + 1, N):
        v = -(4*j - 2) * (j + 1)**2 * t[j]
        v += 2 * sum(m * (3*(j-m) + 1) * choose2[j+1][m] * t[m] * t[j+1-m]
                     for m in range(k + 1, j - k + 1))
        t[j+1] = exact_div(v, (j+1) * (j*j-k*k))

    # From r*f'_k = (r - v_k(4r))*f_k:
    # u[n] = (n!)**2 [r**n] f_k = n! * Pr(LIS <= k).
    u = fac.copy()
    for n in range(k + 1, N + 1):
        v = n*n*u[n-1] - sum(choose2[n][m]*t[m]*u[n-m]
                              for m in range(k + 1, n + 1))
        u[n] = exact_div(v, n)
    return u

rows = [[0] * (n + 2) for n in range(N + 1)]
prev = [1] + [0]*N
for k in range(1, N + 1):
    u = cumulative(k)
    for n in range(k, N + 1):
        rows[n][k] = u[n] - prev[n]
    prev = u

assert rows[5][1:-1] == [1, 41, 61, 16, 1]
for n in range(51, N + 1):
    a = rows[n]
    assert sum(a) == fac[n] and min(a[1:-1]) > 0
    assert a[1] == a[n] == 1 and a[n-1] == (n-1)**2
    assert a[2] == comb(2*n, n)//(n+1) - 1

status = {}
peak = {}
witness = None
for n in range(51, N + 1):
    a = rows[n]
    for depth in range(13):
        sq = [b*b for b in a[1:-1]]
        ac = [l*r for l, r in zip(a, a[2:])]
        if all(sq):
            # Integer lower endpoints of width-10^-6 enclosures for q.
            q, k = max((10**6*p//b, i) for i, (p, b) in enumerate(zip(ac, sq), 1))
            if depth not in peak or q > peak[depth][0]:
                peak[depth] = (q, n, k)
        if all(b >= 3*p for b, p in zip(sq, ac)):
            status[n] = ("certified", depth)
            break
        if depth == 12:
            status[n] = ("checked only", depth)
            break
        nxt = [0] + [b-p for b, p in zip(sq, ac)] + [0]
        if min(nxt) < 0:
            s = depth + 1
            k = next(i for i, b in enumerate(nxt) if b < 0)
            status[n] = ("failed", s)
            if witness is None:
                window = [rows[n][i] if 1 <= i <= n else 0
                          for i in range(k-s, k+s+1)]
                A, B, C = a[k-1:k+2]
                trip = window
                for _ in range(s-1):
                    trip = [b*b-l*r for l, b, r in zip(trip, trip[1:], trip[2:])]
                assert trip == [A, B, C] and B*B < A*C
                witness = (n, k, s, window, A, B, C)
            break
        a = nxt

for result, ns in groupby(status, key=status.get):
    ns = list(ns)
    print(result, "n =", ns[0], "through", ns[-1], "count", len(ns))
print("depth: (floor(10^6 * max q among active rows), n, k)", peak)
if witness is not None:
    n, k, s, window, A, B, C = witness
    print("first witness (n,k,s):", (n,k,s))
    print("original window starting at k =", k-s, ":", window)
    print("Exact (A,B,C): reduce that window s-1 times by b*b-left*right, dropping endpoints.")
    # A compact integer sign certificate, even if the products have millions of bits.
    x, y = B*B, A*C
    h = max(0, y.bit_length()-64)
    while (x >> h) == (y >> h):
        h = max(0, h-64)
    print("h, floor(B^2/2^h), floor(AC/2^h):", h, x >> h, y >> h)
else:
    print("No negative iterate found.")
```
