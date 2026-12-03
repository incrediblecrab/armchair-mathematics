```python
from math import comb, factorial, lcm
from fractions import Fraction

H = 48
N = 4 * H
T = [[0] * (H + 1) for _ in range(N + 1)]  # T[s][t] = [x^(s-t)]P_s
T[0][0] = 1

# Exact Gessel determinant coefficients U_k[s] = #{LIS <= k}.
# Writing F_k(z) = sum U_k[s] z^s/(s!)^2, the adjacent-minor identity is
# F_(k+1) F_(k-1) = F_k (z F_k')' - z (F_k')^2.
# Pairing terms j and s+1-j in the numerator gives the weights W below.
prec = 2 * N - 1
fac = [factorial(s) for s in range(prec + 1)]
B, W = [], []
b = [1]
for s in range(prec):
    B.append([x*x for x in b])
    W.append([(b[j] - b[j-1])**2 for j in range(1, s//2 + 1)])
    b = [1] + [x+y for x, y in zip(b, b[1:])] + [1]

prev = [1] + [0] * prec
cur = [1] * (prec + 1)
for k in range(1, N + 1):
    for s in range(k, min(N, k + H) + 1):
        T[s][s-k] = cur[s] - prev[s]
        assert T[s][s-k] > 0
    if k == N:
        break
    nxt = fac[:k+2]
    for s in range(k + 2, len(cur) - 1):
        num = cur[s+1] + sum(
            w * cur[j] * cur[s+1-j] for j, w in enumerate(W[s], 1)
        )
        sub = sum(B[s][j] * prev[j] * nxt[s-j] for j in range(1, s+1))
        nxt.append(num - sub)
    prev, cur = cur, nxt

assert T[8][:8] == [1, 49, 841, 6105, 17557, 14337, 1429, 1]
assert all(sum(T[s]) == fac[s] for s in range(H + 2))
assert all(T[s][1] == (s-1)**2 for s in range(2, N+1))
print("Exact upper-tail rows ready through", N, flush=True)

def product(a, b, h):
    x, y = T[a], T[b]
    return sum(x[t] * y[h-t] for t in range(h+1))

first_full_negative = []
def D(m, n, h):
    left = product(m-1, n+1, h)
    right = product(m, n, h)
    if left < right and not first_full_negative:
        first_full_negative.append((m, n, m+n-h, left, right, left-right))
    return left - right

def newton(row):
    while row:
        yield row[0]
        row = [y-x for x, y in zip(row, row[1:])]

# Sign counts are ordered (positive, zero, negative).
def record(counts, value):
    counts[0 if value > 0 else 1 if value == 0 else 2] += 1

total = [[0, 0, 0] for _ in range(3)]
negative_newton = []
rays = 0
for h in range(2, H+1):
    p = 2*h - 2
    scale = lcm(*range(1, p+2))
    counts = [[0, 0, 0] for _ in range(3)]
    rows = []
    for u in range(p+1):
        m = 2*h+1+u
        row = [D(m, m+v, h) * (scale // (v+1)) for v in range(p-u+1)]
        rows.append(list(newton(row)))
    stable_min = None
    h2 = {}
    for j in range(p+1):
        for i, a in enumerate(newton([rows[u][j] for u in range(p-j+1)])):
            record(counts[0], a)
            if stable_min is None or a < stable_min[0]:
                stable_min = (a, i, j)
            if a < 0 and len(negative_newton) < 20:
                negative_newton.append(("stable", h, i, j, str(Fraction(a, scale))))
            if h == 2:
                h2[i, j] = str(Fraction(a, scale))
    ray_min = None
    for m in range(3, 2*h+1):
        rays += 1
        coeff = list(newton([D(m, n, h) for n in range(2*h, 4*h)]))
        if (h, m) == (2, 4):
            assert coeff == [19, 45, 38, 12]
        for j, a in enumerate(coeff):
            record(counts[1], a)
            if ray_min is None or a < ray_min[0]:
                ray_min = (a, m, j)
            if a < 0 and len(negative_newton) < 20:
                negative_newton.append(("ray", h, m, j, a))
        for n in range(m, 2*h):
            a = D(m, n, h)
            record(counts[2], a)
            if a == 0:
                assert m+n-h <= 2
    assert sum(counts[0]) == comb(2*h, 2)
    assert sum(counts[1]) == (2*h-2)*(2*h)
    for t in range(3):
        for s in range(3):
            total[t][s] += counts[t][s]
    if h == 2:
        print("h=2 stable coefficients (i,j):", h2)
    if h in (2, 12, 24, 36, 48) or any(c[2] for c in counts):
        a, i, j = stable_min
        print("h", h, "sign counts [stable, rays, finite]", counts,
              "stable minimum (value,i,j)", (str(Fraction(a, scale)), i, j),
              "ray minimum (value,m,order)", ray_min, flush=True)

print("TOTAL sign counts [stable, rays, finite]", total, "rays", rays)
print("Negative Newton coefficients (first 20):", negative_newton)
print("First negative full convolution (m,n,d,left,right,D):", first_full_negative)
```
