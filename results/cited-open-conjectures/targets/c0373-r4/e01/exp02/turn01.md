```python
from math import comb, factorial
import sys

targets = (64, 96, 128, 160, 192)
D = 2 * max(targets)
fac = [factorial(m) for m in range(D + 1)]
rows = {n: [0, 1] for n in targets}
squares, ballot = [], []
for m in range(D + 1):
    b = [comb(m, h) for h in range(m + 1)]
    squares.append([v*v for v in b])
    ballot.append([(b[h] - (b[h-1] if h else 0))**2
                   for h in range(m//2 + 1)])

# F_k(z) = sum_m u_k(m) z^m/(m!)^2.
# F_{k-1} F_{k+1} = F_k (z F_k')' - z (F_k')^2.
# Pairing terms h and m+1-h on the right gives the ballot squares.
prev = [1] + [0]*D
cur = [1]*(D + 1)
for k in range(1, max(targets)):
    degree = len(cur) - 2
    nxt = fac[:k+2]  # u_{k+1}(m) = m! for m <= k+1
    for m in range(k + 2, degree + 1):
        rhs = sum(w * cur[h] * cur[m+1-h] for h, w in enumerate(ballot[m]))
        known = sum(squares[m][h] * prev[h] * nxt[m-h] for h in range(1, m+1))
        nxt.append(rhs - known)
    for n in targets:
        if k+1 <= n:
            rows[n].append(nxt[n] - cur[n])
    prev, cur = cur, nxt

def argmin_ratio(s, p, sites):
    best = None
    for k in sites:
        if p[k] and (best is None or s[k]*p[best] < s[best]*p[k]):
            best = k
    return best

sys.set_int_max_str_digits(0)
scale = 10**6
print("Ratio records are (order, minimizing k, floor(10^6 * minimum ratio)).")
for n in targets:
    a = rows[n] + [0]  # zero padding at both ends; counts occupy 1..n
    assert len(a) == n+2 and all(v > 0 for v in a[1:-1])
    assert sum(a) == fac[n] and a[1] == a[n] == 1
    assert a[2] == comb(2*n, n)//(n+1)-1 and a[n-1] == (n-1)**2
    band = range((n+1)//2, 17*n//25+1)
    print("n =", n, flush=True)
    for t in range(13):
        bad = [k for k in range(1, n+1) if a[k] < 0]
        if bad:
            k = bad[0]
            print("FAIL: order, sites =", t, bad)
            print("window indices and counts =",
                  [(j, rows[n][j] if 1 <= j <= n else 0)
                   for j in range(k-t, k+t+1)])
            if abs(a[k]).bit_length() <= 16000:
                print("negative entry =", a[k])
            else:
                print("Exact entry: shrink the printed window t times by",
                      "w[i]^2-w[i-1]*w[i+1]; the sole remaining integer is negative.")
                print("floor(log2(abs(entry))) =", abs(a[k]).bit_length()-1)
            break
        s = [v*v for v in a]
        p = [0] + [a[k-1]*a[k+1] for k in range(1, n+1)] + [0]
        j = argmin_ratio(s, p, band)
        print((t, j, scale*s[j]//p[j]), flush=True)
        if all(s[k] >= 3*p[k] for k in range(1, n+1)):
            g = argmin_ratio(s, p, range(2, n))
            print("CERTIFIED: global minimizing k, scaled floor =",
                  g, scale*s[g]//p[g], flush=True)
            break
        if t < 12:
            a = [x-y for x, y in zip(s, p)]
    else:
        print("Nonnegative through order 12; threshold 3 not reached.")
```
