```python
from math import comb, factorial
from time import monotonic

N = 220
fac = [factorial(i) for i in range(N + 1)]
# U[k][m] counts permutations of size m with LIS at most k.
U = [[1] + [0] * N for _ in range(N + 1)]

# Rational bounds bracket the larger root of t^2 - 3t + 1.
D, H = 10**8, 261803398
assert H*H - 3*H*D + D*D < 0 < (H+1)**2 - 3*(H+1)*D + D*D

def strong(x, y):
    if x < 2*y:
        return False
    if D*x >= (H+1)*y:
        return True
    if D*x <= H*y and y:
        return False
    return x*x - 3*x*y + y*y >= 0

def check(n, row):
    a = [0] + row + [0]
    j = 0
    last_weak = []
    while True:
        weak = []
        b = [0]
        for k in range(1, n+1):
            x, y = a[k]**2, a[k-1]*a[k+1]
            if x < y:
                print("FAIL n,k,j:", n, k, j+1)
                lo, hi = max(1,k-j-1), min(n,k+j+1)
                print("Initial exact coefficients, starting at k =", lo, ":", row[lo-1:hi])
                for i in (k-1, k, k+1):
                    v = a[i]
                    if v.bit_length() <= 4000:
                        print("preceding entry", i, v)
                    else:
                        print("preceding entry", i, "bit length", v.bit_length())
                return None
            if not strong(x, y):
                weak.append(k)
            b.append(x-y)
        if not weak:
            return j, last_weak
        a = b + [0]
        last_weak = weak
        j += 1

def search():
    start = monotonic()
    runs = []
    for m in range(1, N+1):
        n = m-1
        c = [comb(n,i) for i in range(n+1)]
        w = [v*v for v in c]
        v = [(c[i]-c[i-1])**2 for i in range(1,n//2+1)]
        # For F_k(z) = sum U[k][m] z^m/(m!)^2, radial Toda gives
        # F_{k-1} F_{k+1} = F_k (z F'_k)' - z (F'_k)^2.
        # Extract z^n and pair the terms i and n+1-i to solve for U[k][n+1].
        for k in range(1, m):
            left, mid, right = U[k-1], U[k], U[k+1]
            lhs = sum(wi * left[i] * right[n-i] for i, wi in enumerate(w))
            correction = sum(vi * mid[i] * mid[m-i] for i, vi in enumerate(v, 1))
            mid[m] = lhs - correction
        for k in range(m, N+1):
            U[k][m] = fac[m]
        row = [U[k][m] - U[k-1][m] for k in range(1,m+1)]
        assert all(t > 0 for t in row) and sum(row) == fac[m]
        assert row[0] == row[-1] == 1
        assert m < 2 or U[2][m] == comb(2*m,m)//(m+1)
        if m == 10:
            assert row == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
        result = check(m, row)
        if result is None:
            print("Earlier certificate depth ranges (first n, last n, depth):", runs)
            return
        j, weak = result
        if not runs or runs[-1][2] != j:
            runs.append([m,m,j])
        else:
            runs[-1][1] = m
        if m <= 60:
            assert j == sum(m >= threshold for threshold in (8,13,25,50))
        if m % 25 == 0 or m == N:
            print("Certified through", m, "depth", j, "last weak k range",
                  (weak[0],weak[-1]) if weak else None,
                  "seconds", round(monotonic()-start,1), flush=True)
    print("First invariant depths (first n, last n, depth):", runs)

search()
```
