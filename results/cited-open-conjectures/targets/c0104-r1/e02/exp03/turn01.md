```python
from functools import lru_cache
from itertools import permutations
import sys
import numpy as np

sys.set_int_max_str_digits(0)
I, gaps = (0, 1, 3), (0, 1, 4)

@lru_cache(maxsize=24)
def entry(n):
    # A + z B = U_n(t,z) mod z^2, in ascending powers of t.
    A, B = [1], [0]
    for h in range(1, n):
        c = n - h
        a, b = [0] * (h + 1), [0] * (h + 1)
        for k, (u, v) in enumerate(zip(A, B)):
            a[k] += c*u
            a[k+1] += h*u
            b[k] += c*v + u
            b[k+1] += h*v
        A, B = a, b
    assert sum(A) == n**(n-1) and n*sum(B) == (n-1)*sum(A)
    return np.array(A, dtype=object), np.array(B, dtype=object)

def term(indices, p):
    (A, B), (C, D), (F, G) = map(entry, sorted(indices))
    AC = np.convolve(A, C)
    BC_AD = np.convolve(B, C) + np.convolve(A, D)
    lo, hi = max(0, p+1-len(F)), min(len(AC), p+1)
    rev = slice(p-hi+1, p-lo+1)
    return int(AC[lo:hi] @ G[rev][::-1] + BC_AD[lo:hi] @ F[rev][::-1])

Ns = [*range(1, 129), 160, 192, 256, 320]
counts = [0, 0, 0]
minimum = None
for N in Ns:
    p, q = (3*N+5)//2, (3*N+6)//2
    sums = [0, 0]
    for s in permutations(range(3)):
        parity = sum(s[i] > s[j] for i in range(3) for j in range(i+1, 3)) % 2
        sums[parity] += term([N+I[i]+gaps[s[i]] for i in range(3)], p)
    E, O = sums
    delta = E-O
    counts[1 + (delta > 0) - (delta < 0)] += 1
    minimum = min(minimum, (delta, N)) if minimum is not None else (delta, N)
    if N <= 4 or delta <= 0:
        print("N,p,q,even,odd,coefficient:", N, p, q, E, O, delta, flush=True)
    if N in (8, 16, 32, 64, 128, 160, 192, 256, 320):
        # Exact integer diagnostics even when E and O nearly cancel.
        print("N, coefficient digits, floor(10^6 * N^3 * (E-O)/(E+O)):",
              N, len(str(abs(delta))), 10**6*N**3*delta//(E+O), flush=True)
    if delta < 0:
        break
print("negative, zero, positive:", *counts, "minimum (coefficient,N):", minimum)
```
