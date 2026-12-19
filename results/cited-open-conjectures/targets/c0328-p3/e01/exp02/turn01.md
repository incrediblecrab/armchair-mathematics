```python
from itertools import chain
from math import gcd

N = 3600
p = [1] + [0] * N
P = {}
for r in (2, 3, 4):
    for n in range(r, N + 1):
        p[n] += p[n - r]
    P[r] = tuple(p)

def subset_shifts(r, s, midpoint):
    terms = [(0, 1)]
    for i in range(1, r + 1):
        terms += [(u + s + i, -sign) for u, sign in terms
                  if u + s + i <= midpoint]
    return terms

def H(r, terms, k):
    return sum(sign * P[r][k - u] for u, sign in terms if u <= k)

def gaussian_pair(r, s, k):
    # Independent extraction of the coefficients at k-1 and k.
    f = [1] + [0] * k
    for i in range(1, r + 1):
        for j in range(i, k + 1):
            f[j] += f[j - i]
        for j in range(k, s + i - 1, -1):
            f[j] -= f[j - s - i]
    return (f[k - 1] if k else 0, f[k])

for region in ("width window", "remaining left half"):
    for a, b in ((2, 3), (2, 4), (3, 4)):
        g = gcd(a, b)
        widths = checked = ties = negatives = 0
        minimum = last_tie = minimum_at_600 = first_failure = None
        for t in range(1, 601):
            c, d = a * t // g, b * t // g
            if c < b:
                continue
            widths += 1
            m = b * c // 2
            assert a * d == b * c and c <= m <= N
            hi = min(d, m)
            ks = (range(c + 1, hi + 1) if region == "width window"
                  else chain(range(c + 1), range(hi + 1, m + 1)))
            B, A = subset_shifts(b, c, m), subset_shifts(a, d, m)
            for k in ks:
                x, y = H(b, B, k), H(a, A, k)
                gap = x - y
                row = (gap, t, k, x, y)
                checked += 1
                if minimum is None or gap < minimum[0]:
                    minimum = row
                if t == 600 and (minimum_at_600 is None or gap < minimum_at_600[0]):
                    minimum_at_600 = row
                if gap == 0:
                    ties += 1
                    last_tie = row
                elif gap < 0:
                    negatives += 1
                    if first_failure is None:
                        u, v = gaussian_pair(b, c, k), gaussian_pair(a, d, k)
                        assert u[1] - u[0] == x and v[1] - v[0] == y
                        first_failure = ((a, b, c, d, k), (x, y), u, v)
        print(region, (a, b), "widths", widths, "degrees", checked,
              "ties", ties, "negative", negatives)
        print("  (gap,t,k,Hbc,Had): min", minimum, "last tie", last_tie,
              "min at t=600", minimum_at_600)
        if first_failure is not None:
            print("  COUNTEREXAMPLE ((a,b,c,d,k),(Hbc,Had),Gbc pair,Gad pair):",
                  first_failure)
```
