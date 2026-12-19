```python
from bisect import bisect_left
from itertools import permutations
from math import comb, factorial, isqrt

def shoulder(n, k):
    m = n - k
    assert 0 <= m <= k
    term = comb(n, k)**2 * factorial(m)
    total = term
    for h in range(m):
        num = term * (2*k + 2*h) * (2*k + 2*h + 1) * (m - h)
        den = (h + 1) * (2*k + h) * (k + h + 1)**2
        term, rem = divmod(num, den)
        assert rem == 0
        total += -term if h % 2 == 0 else term
    return total

# Check the input formula directly against the permutation definition.
for n in range(1, 9):
    counts = [0] * (n + 1)
    for p in permutations(range(n)):
        tails = []
        for x in p:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        counts[len(tails)] += 1
    assert all(shoulder(n, k) == counts[k] for k in range((n+1)//2, n+1))

S = 10**12
R_floor = (3*S + isqrt(5*S*S)) // 2

def clears(A, B, q):
    if q != R_floor:
        return q > R_floor
    return 2*A >= 3*B and (2*A - 3*B)**2 >= 5*B**2

def check(n, depth):
    center = 2*n - (isqrt(8*n*n) + 1)//2
    left, right = center - 10, center + 10
    lo, hi = left - depth - 1, right + depth + 1
    a = [shoulder(n, k) for k in range(lo, hi+1)]
    print(f"n={n} center={center} target=[{left},{right}] input=[{lo},{hi}]", flush=True)
    for j in range(depth+1):
        for i, x in enumerate(a):
            if x <= 0:
                print("NONPOSITIVE", n, lo+i, j, "sign", (x > 0) - (x < 0), flush=True)
                return
        best_q = None
        misses = []
        for k in range(left, right+1):
            i = k - lo
            A, B = a[i]**2, a[i-1]*a[i+1]
            q = (S*A)//B
            if (best_q is None or q < best_q or
                    (q == best_q and A*best_B < best_A*B)):
                best_k, best_q, best_A, best_B = k, q, A, B
            if not clears(A, B, q):
                misses.append(k)
        print("depth", j, "argmin", best_k, "floor(1e12*min_ratio)", best_q,
              "below_R", len(misses),
              "below_R_span", (misses[0], misses[-1]) if misses else None, flush=True)
        if not misses or j == depth:
            break
        a = [a[i]**2 - a[i-1]*a[i+1] for i in range(1, len(a)-1)]
        lo += 1

for n, depth in [(401, 7), (776, 8), (777, 8)]:
    check(n, depth)
```
