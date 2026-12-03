```python
from collections import Counter

def gaussian(r, s, K):
    # Truncate the paper's product at degree K, using exact integers.
    p = [1] + [0] * K
    for i in range(1, r + 1):
        for n in range(i, K + 1):
            p[n] += p[n - i]
        for n in range(K, s + i - 1, -1):
            p[n] -= p[n - s - i]
    return p

def h_table(r, K):
    p = [1] + [0] * K
    for i in range(2, r + 1):
        for n in range(i, K + 1):
            p[n] += p[n - i]
    return p

H = {r: h_table(r, 6 * 51) for r in (3, 4)}

def F(r, s, k):
    return H[r][k] - sum(H[r][k - s - i]
                         for i in range(1, r + 1) if k >= s + i)

def slope(t, j):
    k = 6 * t - j
    return F(4, 3 * t, k) - F(3, 4 * t, k)

small = []
for t in range(2, 16):
    K = 6 * t
    D = [a - b for a, b in zip(gaussian(4, 3*t, K), gaussian(3, 4*t, K))]
    if t == 2:
        print("t=2, D[10:13]:", D[10:13])
    for j in range(min(24, K)):
        k = K - j
        v = D[k] - D[k - 1]
        assert v == slope(t, j)
        small.append((v, t, k))
print("small: count, minimum slope, zero count, first negative (slope,t,k):",
      len(small), min(v for v, _, _ in small), sum(v == 0 for v, _, _ in small),
      next((row for row in small if row[0] < 0), None))

# On t=t0+12*m the exact slope is A+B*m+C*binom(m,2):
# H_r is quasipolynomial of period dividing 12 and degree at most r-2,
# and all shifted arguments are nonnegative here.
print("j | min A | distinct B | distinct C")
zero_polys = Counter()
for j in range(24):
    triples = []
    for t0 in range(16, 28):
        x, y, z = (slope(t0 + 12*m, j) for m in range(3))
        A, B, C = x, y - x, z - 2*y + x
        triples.append((A, B, C))
        if (A, B, C) == (0, 0, 0):
            zero_polys[j] += 1
        if min(A, B, C) < 0:
            print("requires sign analysis: j,t0,A,B,C =", j, t0, A, B, C)
    print(j, min(a for a, b, c in triples),
          sorted({b for a, b, c in triples}), sorted({c for a, b, c in triples}))
print("identically zero residue polynomials by offset:", dict(zero_polys))
```
