```python
from functools import lru_cache
from itertools import permutations
from math import factorial, prod
import sys
import numpy as np

sys.set_int_max_str_digits(0)

@lru_cache(maxsize=8)
def moment(n):
    e = [1] + [0] * n
    for i in range(1, n + 1):
        q = n + 1 - i
        for j in range(i, 0, -1):
            e[j] = q * e[j] + i * e[j - 1]
        e[0] *= q
    assert e[0] == factorial(n) and e == e[::-1] and sum(e) == (n + 1)**n
    return np.array(e, dtype=object)

def triple(x, y, z, k):
    xy = np.convolve(x, y)  # dtype=object: all operations use Python integers
    lo, hi = max(0, k - len(z) + 1), min(k, len(xy) - 1)
    return sum(xy[d] * z[k - d] for d in range(lo, hi + 1))

def independent_check(s, k):
    perms = list(permutations(range(3)))
    indices = [tuple(s + i + p[i] for i in range(3)) for p in perms]
    # Each unsigned product's value at 1 bounds every coefficient, so
    # extraction from its value at base 2**w involves no carries.
    w = max(prod((n + 1)**n for n in ns) for ns in indices).bit_length()
    base = 1 << w
    vals = {n: prod(n + 1 - i + i * base for i in range(1, n + 1))
            for n in range(s, s + 5)}
    total = 0
    for p, ns in zip(perms, indices):
        inversions = sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        term = prod(vals[n] for n in ns)
        total += (-1)**inversions * ((term >> (w * k)) & (base - 1))
    return total

shifts = [*range(129), 191, 192, 255, 256, 383, 384, 511, 512]
show = {1, 4, 7, 8, 16, 32, 64, 127, 128, 255, 256, 511, 512}
positive = zero = negative = 0
scale = 10**6
print("s k | floors of 10^6 times: s^2*D/B, s*A/H, s*B/H, s*C/H, s^3*D/H")
for s in shifts:
    S = 3*s + 6
    k = S // 2
    x0, x1, x2, x3, x4 = map(moment, range(s, s + 5))
    H = triple(x0, x2, x4, k)
    U = triple(x1, x1, x4, k)
    V = triple(x0, x3, x3, k)
    W = triple(x1, x2, x3, k)  # occurs in two permutations
    Z = triple(x2, x2, x2, k)
    A, B, C = H - U, V - W, W - Z
    D = A + C - B
    if s <= 7:
        assert D == independent_check(s, k)
    if s == 7 or D <= 0:
        print("exact:", dict(I=(0, 1, 2), J=(s, s+1, s+2), k=k,
                             b_degree=S-k, A=A, B=B, C=C, D=D), flush=True)
    positive += D > 0
    zero += D == 0
    negative += D < 0
    if s in show:
        assert B > 0 and H > 0
        print(s, k, "|", scale*s*s*D//B, scale*s*A//H, scale*s*B//H,
              scale*s*C//H, scale*s**3*D//H, flush=True)
print("central coefficients:", dict(tested=len(shifts), positive=positive,
                                    zero=zero, negative=negative))
```
