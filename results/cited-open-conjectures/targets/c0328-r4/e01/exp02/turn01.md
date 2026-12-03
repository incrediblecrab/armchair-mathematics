```python
def product_increments(r, s, m):
    # Coefficients through q^m of (1-q) times the paper's Gaussian quotient.
    v = [1] + [0] * m
    for j in range(2, r + 1):
        for k in range(j, m + 1):
            v[k] += v[k - j]
    for j in range(s + 1, s + r + 1):
        for k in range(m, j - 1, -1):
            v[k] -= v[k - j]
    return v

def P(n):
    return ((n + 3)**2 + 3) // 12 if n >= 0 else 0

def increments(t, k):
    big = P((k - 3 * (k % 2)) // 2) - P(k - 3*t - 1)
    n = k - 4*t - 1
    small = k // 6 + 1 - int(k % 6 == 1) - (n // 2 + 1 if n >= 0 else 0)
    return big, small

checked = 0
minimum = None
for t in range(2, 257):
    m = 6*t
    big = product_increments(4, 3*t, m)
    small = product_increments(3, 4*t, m)
    for k in range(m + 1):
        assert increments(t, k) == (big[k], small[k]), (t, k)
        margin = big[k] - small[k]
        minimum = margin if minimum is None else min(minimum, margin)
        if margin < 0:
            print("COUNTEREXAMPLE (a,b,c,d), k, separate increments:",
                  (3, 4, 3*t, 4*t), k, big[k], small[k])
            raise SystemExit
        checked += 1
    if t in (2, 3, 32, 255, 256):
        print("t =", t, "margins at h=0,...,5:",
              [big[m-h] - small[m-h] for h in range(6)])
print("direct product: ranks checked =", checked, "minimum margin =", minimum)

# k <= 3t needs no search: the unrestricted partitions into 2,3
# inject into those into 2,3,4. Cover the remaining ranks by two regions.
def margin_xy(region, x, y):
    if region == 1:                  # x=k-3t-1, y=4t-k
        t, k = x + y + 1, 4*x + 3*y + 4
    else:                            # x=k-4t-1, y=6t-k
        assert (x + y) % 2 == 1
        t, k = (x + y + 1) // 2, 3*x + 2*y + 3
    a, b = increments(t, k)
    return a - b

# On x=i+12X, y=j+12Y, all floor residues are fixed. The margin is
# quadratic, so its six Newton coefficients determine it for all X,Y.
for region in (1, 2):
    rows = []
    for i in range(12):
        for j in range(12):
            if region == 2 and (i + j) % 2 == 0:
                continue
            def F(X, Y):
                return margin_xy(region, i + 12*X, j + 12*Y)
            c = F(0, 0)
            dx, dy = F(1, 0) - c, F(0, 1) - c
            dxx = F(2, 0) - c - 2*dx
            dxy = F(1, 1) - c - dx - dy
            dyy = F(0, 2) - c - 2*dy
            rows.append((c, dx, dy, dxx, dxy, dyy))
    print("region", region, "residue classes:", len(rows),
          "Newton coefficient ranges [1,X,Y,binom(X,2),XY,binom(Y,2)]:",
          [(min(col), max(col)) for col in zip(*rows)])
```
