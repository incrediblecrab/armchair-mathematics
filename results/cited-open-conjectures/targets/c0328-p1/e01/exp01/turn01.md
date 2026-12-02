```python
def gaussian(r, s, limit):
    f = [1] + [0] * limit
    for t in range(1, r + 1):
        for k in range(t, limit + 1):
            f[k] += f[k - t]
        for k in range(limit, s + t - 1, -1):
            f[k] -= f[k - s - t]
    return f

# Independent coefficient check: P[n] counts x + 2y + 3z = n.
P = [1] + [0] * 3000
for t in (1, 2, 3):
    for n in range(t, len(P)):
        P[n] += P[n - t]

def p(n):
    return P[n] if n >= 0 else 0

tested = negatives = zeros = endpoint_zeros = formula_mismatches = 0
first_negative = min_interior = None
for m in range(3, 1001):
    limit = 6 * m
    wide = gaussian(4, 3 * m, limit)
    narrow = gaussian(3, 4 * m, limit)
    i = 1 if m % 2 else 2  # Least admissible i; its interval contains the rest.
    j = 3 * (m - i) // 2
    for k in range(6 * i + 2 * j + 1, limit, 2):
        dw = wide[k] - wide[k - 1]
        dn = narrow[k] - narrow[k - 1]
        h = dw - dn
        u = (k - 1) // 2
        formula = p(u - 3) - p(2 * u - 3 * m) + max(0, u - 2 * m + 1)
        formula_mismatches += h != formula
        tested += 1
        negatives += h < 0
        zeros += h == 0
        endpoint_zeros += h == 0 and k == limit - 1
        if h < 0 and first_negative is None:
            first_negative = (m, k, wide[k-1:k+1], narrow[k-1:k+1])
        if k != limit - 1:
            candidate = (h, m, k)
            if min_interior is None or candidate < min_interior:
                min_interior = candidate
        if m == 3 or (m == 1000 and k >= limit - 3):
            print(f"m={m} k={k}: H={dw}-{dn}={h}")
print("tested, negatives, zeros, endpoint zeros:", tested, negatives, zeros, endpoint_zeros)
print("minimum away from last odd rank (H,m,k):", min_interior)
print("restricted-partition formula mismatches:", formula_mismatches)
print("first negative (m,k,wide pair,narrow pair):", first_negative)
```
