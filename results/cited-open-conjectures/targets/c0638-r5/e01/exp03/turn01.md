```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial, isqrt, prod

sizes = (51, 54, 57, 60, 63, 66)
limit = max(sizes)
fac = [factorial(i) for i in range(limit + 1)]
W = {n: [[0] * (n + 1) for _ in range(n + 1)] for n in sizes}
shapes = Counter()
shifted = []

def top_row_hooks(x):
    # For a new top row of width j above h rows, x=j+h.
    # Its hooks are 1,...,x except the distances x-y to the old shifted rows.
    return fac[x] // prod(x - y for y in shifted)

def enumerate_tails(used, min_width, tail_hooks):
    h = len(shifted)
    for n in reversed(sizes):
        j = n - used
        if j < min_width:
            break
        f, rem = divmod(fac[n], tail_hooks * top_row_hooks(j + h))
        assert rem == 0
        W[n][j][h + 1] += f * f
        shapes[n] += 1
    # Append a row above the tail, leaving room for at least one more row.
    for a in range(min_width, (limit - used) // 2 + 1):
        x = a + h
        hooks = tail_hooks * top_row_hooks(x)
        shifted.append(x)
        enumerate_tails(used + a, a, hooks)
        shifted.pop()

enumerate_tails(0, 1, 1)

def sign(x):
    return (x > 0) - (x < 0)

def ppm(q):
    return 10**6 * q.numerator // q.denominator

records = []
for n in sizes:
    w = W[n]
    P = [sum(row) for row in w]
    assert sum(P) == fac[n]
    assert all(w[j][h] == w[h][j] for j in range(1, n + 1)
               for h in range(1, n + 1))
    for h in range(1, n + 1):
        assert w[n + 1 - h][h] == comb(n - 1, h - 1)**2
        if n % h == 0:
            j = n // h
            rectangle_hooks = prod(fac[j + t] // fac[t] for t in range(h))
            assert w[j][h] == (fac[n] // rectangle_hooks)**2

    lo, hi = isqrt(n), isqrt(4 * n) - 3
    signs, full_ppm, cross_ppm = Counter(), [], []
    for k in range(lo, hi + 1):
        L, M, R = P[k - 1:k + 2]
        D = M*M - L*R
        B = sum(b*b - a*c for a, b, c in zip(w[k-1], w[k], w[k+1]))
        X = D - B
        full = Fraction(D, M*M)
        cross = Fraction(X, M*M)
        records.append((n, k, L, M, R, D, B, X, full, cross))
        signs[sign(D), sign(B), sign(X)] += 1
        full_ppm.append(ppm(full))
        cross_ppm.append(ppm(cross))
        if D <= 0:
            print("nonpositive full gap: n,k,L,M,R,D,B,D-B", n,k,L,M,R,D,B,X)
    print("n,partitions,k-range:", n, shapes[n], (lo, hi))
    print("  signs (D,B,D-B):", dict(signs))
    print("  floor(10^6 D/P_k^2), increasing k:", full_ppm)
    print("  floor(10^6 (D-B)/P_k^2), increasing k:", cross_ppm)

print("Total tested:", len(records))
for label, idx in (("weakest full gap", 8), ("weakest cross-height contribution", 9)):
    rec = min(records, key=lambda r: r[idx])
    print(label, "n,k,L,M,R,D,B,D-B:", *rec[:8])
```
