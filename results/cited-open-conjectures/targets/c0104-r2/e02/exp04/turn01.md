```python
from itertools import permutations
from math import exp, log, pi, sqrt
from time import monotonic
import numpy as np

perms = list(permutations(range(4)))
sign = {p: (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
        for p in perms}
identity = (0, 1, 2, 3)

def experiment(N):
    # Entry (i,j) is Q_{N+i+j}; arrays are indexed by (A-degree,B-degree).
    one = np.zeros((N+1, N+1), dtype=object)
    one[0, 0] = 1

    def times_Q(f, n):
        for h in range(1, n):
            g = f.copy()
            g[1:, :] += h * f[:-1, :]
            g[:, 1:] += (n-h) * f[:, :-1]
            f = g
        return f

    Q = [times_Q(one, N+k) for k in range(7)]
    pairs = {}
    def pair(k, l):
        k, l = sorted((k, l))
        if (k, l) not in pairs:
            pairs[k, l] = times_Q(Q[l], N+k)
        return pairs[k, l]

    even = odd = 0
    for p in perms:
        k, l, u, v = (i+p[i] for i in range(4))
        left, right = pair(k, l), pair(u, v)
        # Exact [A^N B^N] of the product of the two pairs.
        term = int((left * right[::-1, ::-1]).sum())
        if p == identity:
            ref = term
        if sign[p] == 1:
            even += term
        else:
            odd += term
    return even, odd, ref

start = monotonic()
samples = set(range(7)) | {8, 12, 16, 24, 32, 40, 48, 64, 80, 96}
results = {}
for N in [*range(33), 40, 48, 64, 80, 96]:
    even, odd, ref = experiment(N)
    C = even - odd
    results[N] = C
    if N == 3:
        assert C == 240
    if N in samples or C < 0:
        print("N =", N, " C_N =", C, flush=True)
        if N <= 6 or C < 0:
            print("  even, odd, identity =", even, odd, ref)
        if N >= 3:
            logT = (log(768) + 6 + N*log(16) + (2*N-1)*log(N)
                    - log(pi*sqrt(15)))
            print("  identity/T_N = %.8g; N^6*C_N/identity = %.10g; "
                  "N^6*C_N/(even/12) = %.10g" %
                  (exp(log(ref)-logT), N**6*C/ref, 12*N**6*C/even),
                  flush=True)
    if C < 0 or monotonic()-start > 195:
        break
print("tested:", list(results))
print("zero:", [n for n,c in results.items() if c == 0],
      "negative:", [n for n,c in results.items() if c < 0],
      "positive:", sum(c > 0 for c in results.values()))
print("predicted scaled limit:", 2187/1024)
```
