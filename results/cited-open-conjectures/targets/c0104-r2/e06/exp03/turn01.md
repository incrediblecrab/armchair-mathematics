```python
from math import comb

def truncated_P(n, k):
    c = [[0] * (k + 1) for _ in range(k + 1)]
    c[0][0] = 1
    zero = [0] * (k + 1)
    for h in range(1, n):
        g = n - h
        for i in range(min(h, k), -1, -1):
            row = c[i]
            below = c[i - 1] if i else zero
            c[i] = [row[0] + h * below[0]] + [
                v + h * u + g * w for v, u, w in zip(row[1:], below[1:], row)
            ]
    assert all(c[i][j] == c[j][i] for i in range(k + 1) for j in range(i))
    if n:
        for m in range(min(k, n - 1) + 1):
            assert sum(c[i][m-i] for i in range(m + 1)) == comb(n-1, m) * n**m
    return c

def target(A, B, k):
    return sum(A[i][j] * B[k-i][k-j] for i in range(k+1) for j in range(k+1))

ks = list(range(25)) + [32, 40, 48, 64]
results = []
print("k | sign | floor(10^9 * k^3 * (E-O)/E) | floor(10^6 * k * (2-k^3*(E-O)/E))")
for k in ks:
    n = k*k
    A, B, C = (truncated_P(n+s, k) for s in range(3))
    E, O = target(A, C, k), target(B, B, k)
    D = E - O
    print(k, (D > 0) - (D < 0), 10**9*k**3*D//E, 10**6*k*(2*E-k**3*D)//E, flush=True)
    if k <= 4 or D < 0:
        print("exact (k, I, J, x-exponent, E, O, E-O):",
              (k, (0, 1), (n, n+1), 2*n+2-2*k, E, O, D), flush=True)
    results.append((k, E, D))

print("positive / zero / negative:", tuple(sum((d > 0)-(d < 0) == s for _, _, d in results)
                                           for s in (1, 0, -1)))
print("scaled gap strictly increasing on positive tested k:",
      all(k**3*d*f < l**3*e*g for (k,g,d),(l,f,e) in zip(results[1:], results[2:])))
```
