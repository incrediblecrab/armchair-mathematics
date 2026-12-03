```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial

P = [[1]]
prev = {(): 1}
for s in range(1, 46):
    curr = defaultdict(int)
    for shape, f in prev.items():
        for i, width in enumerate(shape):
            if i == 0 or shape[i - 1] > width:
                curr[shape[:i] + (width + 1,) + shape[i + 1:]] += f
        curr[shape + (1,)] += f
    row = [0] * (s + 1)
    for shape, f in curr.items():
        row[shape[0]] += f * f
    assert sum(row) == factorial(s)
    assert sum(row[1:3]) == comb(2 * s, s) // (s + 1)
    P.append(row)
    prev = curr

def convolution(a, b):
    c = [0] * (a + b + 1)
    for i, u in enumerate(P[a][1:], 1):
        for j, v in enumerate(P[b][1:], 1):
            c[i + j] += u * v
    return c

pairs = checked = negatives = 0
first_negative = None
equal_degrees = Counter()
best = first_shoulder = None
per_n = []
for n in range(18, 45):
    local = None
    for m in range(2, n):
        pairs += 1
        A = convolution(m - 1, n + 1)
        B = convolution(m, n)
        mode = max(d for d, b in enumerate(B) if b == max(B))
        for d in range(2, m + n + 1):
            a, b = A[d], B[d]
            checked += 1
            if a < b:
                negatives += 1
                if first_negative is None:
                    first_negative = (m, n, d, a, b)
            elif a == b:
                equal_degrees["bottom" if d == 2 else "top" if d == m+n else "interior"] += 1
            if mode < d < m + n:
                entry = (Fraction(a, b), m, n, d, mode, a, b)
                if local is None or entry < local:
                    local = entry
                if best is None or entry < best:
                    best = entry
                if d == mode + 1 and (first_shoulder is None or entry < first_shoulder):
                    first_shoulder = entry
    per_n.append(local)

print("pairs, supported degrees, negatives, first negative:", pairs, checked, negatives, first_negative)
print("equalities by location:", dict(equal_degrees))
print("records are (A/B, m, n, d, mode, A, B)")
print("minimum strictly above mode, excluding top:", best)
print("minimum at mode+1:", first_shoulder)
print("locations of per-n minima (gap, distance from top):",
      Counter((e[2]-e[1], e[1]+e[2]-e[3]) for e in per_n))
print("per-n minimum ratios at n=18,30,44:", *(str(per_n[n-18][0]) for n in (18, 30, 44)))
```
