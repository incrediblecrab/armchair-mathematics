```python
from collections import deque

grid = set(range(2, 257)) | {384, 512, 768, 1024, 1536, 2048}
needed = {N + j for N in grid for j in range(3)}
samples = {2, 3, 4, 5, 6, 8, 16, 32, 64, 128, 256, 384, 512, 768, 1024, 1536, 2048}
scale = 10**12

def layers(n, e):
    # At x=1, (8.1) is sum_k e[k]*(a-b)^k*(1+n*b)^(n-1-k).
    # Extract only b-degrees 0, 1, 2.
    s = e + [0, 0]
    f, g = [], []
    for u in range(n):
        t = n - 1 - u
        f.append(n*t*s[u] - (u+1)*s[u+1])
        g.append(n*n*(t*(t-1)//2)*s[u]
                 - n*(u+1)*(t-1)*s[u+1]
                 + ((u+1)*(u+2)//2)*s[u+2])
    return e, f, g

def product_target(A, B, u):
    return sum(A[j][k] * B[2-j][u-k]
               for j in range(3) for k in range(u+1))

recent = deque(maxlen=3)
e = [1]  # Elementary symmetric coefficients of 1,...,n-1 at n=1.
counts = [0, 0, 0]
for n in range(1, max(grid) + 3):
    recent.append(layers(n, e) if n in needed else None)
    N = n - 2
    if N in grid:
        A, B, C = recent
        E = product_target(A, C, N-2)
        O = product_target(B, B, N-2)
        D = E - O
        counts[0 if D < 0 else 1 if D == 0 else 2] += 1
        if N <= 8 or D <= 0:
            print("N, E, O, signed coefficient:", N, E, O, D)
        if N in samples:
            print("N, floor(10^12 * N*(E-O)/E):", N, scale*N*D//E)
    e = [1] + [e[k] + n*e[k-1] for k in range(1, n)] + [n*e[-1]]
print("negative, zero, positive:", *counts)
```
