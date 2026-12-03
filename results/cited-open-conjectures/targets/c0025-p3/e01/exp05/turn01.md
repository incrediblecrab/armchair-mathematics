```python
from fractions import Fraction
from functools import cache
from math import factorial

N = 72
fact = [factorial(i) for i in range(N + 1)]
weight = [tuple(fact[r-1] // fact[r-j] for j in range(1, r+1))
          for r in range(N + 1)]
best = None
tested = 0

def scan(k):
    target = 1 << k
    @cache
    def count(r, sums):
        # If even all remaining letters cannot bridge the gap, any completion works.
        if r + sums.bit_length() - 1 < k:
            return (1, 0) if r < 2 else (fact[r] // 2, fact[r] // 2)
        even = odd = 0
        for j, w in enumerate(weight[r], 1):
            s = sums if j > k else (sums | (sums << j)) & (2 * target - 1)
            if s & target:
                continue
            e, o = count(r-j, s)
            if j % 2 == 0:
                e, o = o, e
            even += w * e
            odd += w * o
        return even, odd

    rows = []
    for n in range(5, N + 1):
        if 2*k >= n or 325*k >= 89*n:
            continue
        D, _ = count(n, 1)
        row = (Fraction(2*D, fact[n]), n, k, D)
        rows.append(row)
        if 650*D < 89*fact[n]:
            print("VIOLATION:", row, "650D =", 650*D, "89n! =", 89*fact[n], flush=True)
    count.cache_clear()
    return rows

for k in range(2, (89*N - 1)//325 + 1):
    rows = scan(k)
    tested += len(rows)
    m = min(rows)
    best = m if best is None else min(best, m)
    print("k =", k, "minimum at n =", m[1], "delta ~", round(float(m[0]), 8),
          "delta at n=72 ~", round(float(rows[-1][0]), 8), flush=True)

print("tested =", tested, "exact minimum (delta,n,k,D) =", best)
print("650D - 89n! at minimum =", 650*best[3] - 89*fact[best[1]])
```
