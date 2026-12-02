```python
from math import factorial, prod, lcm
from fractions import Fraction
from functools import lru_cache

R, S = 32, 128
fac = [factorial(s) for s in range(S + 1)]

def partitions(j, cap):
    if j == 0:
        yield ()
    else:
        for a in range(min(j, cap), 0, -1):
            for tail in partitions(j - a, a):
                yield (a,) + tail

def hookprod(shape):
    heights = [sum(v > c for v in shape) for c in range(shape[0] if shape else 0)]
    return prod(v - c + heights[c] - i - 1
                for i, v in enumerate(shape) for c in range(v))

parts = [list(partitions(j, j)) for j in range(R + 1)]
fall = [[fac[s] // fac[s-k] for k in range(min(s, R) + 1)] for s in range(S + 1)]
b = [[0] * (R + 1) for _ in range(S + 1)]
for j, shapes in enumerate(parts):
    for mu in shapes:
        ell = len(mu)
        H = hookprod(mu)
        offsets = tuple(a - v - j for a, v in enumerate(mu, 1))
        for s in range(max(1, j + (mu[0] if mu else 0)), S + 1):
            # First-row hook formula for shape (s-j, mu).
            f, rem = divmod(fall[s][j-ell] * prod(s + u for u in offsets), H)
            assert rem == 0
            b[s][j] += f * f

assert b[6][:6] == [1, 25, 181, 381, 131, 1]
assert all(sum(b[s]) == fac[s] for s in range(1, R + 2))
assert all(b[s][1] == (s-1)**2 for s in range(2, S + 1))

actual_negatives = []
def difference(m, n, r):
    A = sum(b[m-1][j] * b[n+1][r-j] for j in range(r + 1))
    B = sum(b[m][j] * b[n][r-j] for j in range(r + 1))
    if A < B:
        actual_negatives.append((m, n, r, A, B))
    return A - B

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [y-x for x, y in zip(values, values[1:])]
    return out

names = ("mixed Q", "short m, Newton D", "short m, direct D")
total = [[0, 0, 0] for _ in names]  # negative, zero, positive
least_positive = [None] * 3
first_negative = [None] * 3
passed, strict_mixed, strict_short = [], [], []
zero_degrees = [0, 0, 0]  # d<2, d=2, d>2

for r in range(2, R + 1):
    counts = [[0, 0, 0] for _ in names]
    minima = [None] * 3
    def record(kind, value, location):
        k = (value > 0) - (value < 0) + 1
        counts[kind][k] += 1
        if value > 0 and (minima[kind] is None or value < minima[kind][0]):
            minima[kind] = (value, location)
        if value < 0 and first_negative[kind] is None:
            first_negative[kind] = (value, location)

    E = 2*r - 2
    L = lcm(*range(1, E + 2))
    rows = []
    for h in range(E + 1):
        m = 2*r + 1 + h
        rows.append(newton([difference(m, m+g, r) * (L // (g+1))
                            for g in range(E + 1 - h)]))
    small_example = {}
    for j in range(E + 1):
        for i, scaled in enumerate(newton([row[j] for row in rows[:E+1-j]])):
            c = Fraction(scaled, L)
            record(0, c, (r, i, j))
            if r == 2:
                small_example[i, j] = c
    assert sum(counts[0]) == (E+1)*(E+2)//2

    for m in range(2, 2*r + 1):
        for k, c in enumerate(newton([difference(m, n, r) for n in range(2*r, 4*r)])):
            record(1, c, (r, m, k))
            if k == 2*r-1:
                assert c == fac[2*r] // fac[r]
        for n in range(m, 2*r):
            d = m + n - r
            D = difference(m, n, r)
            record(2, D, (r, m, n, d))
            if D == 0:
                zero_degrees[0 if d < 2 else 1 if d == 2 else 2] += 1
    assert sum(counts[1]) == (2*r-1)*2*r
    assert sum(counts[2]) == (2*r-2)*(2*r-1)//2

    if not any(t[0] for t in counts):
        passed.append(r)
    if counts[0][:2] == [0, 0]:
        strict_mixed.append(r)
    if counts[1][:2] == [0, 0]:
        strict_short.append(r)
    for a in range(3):
        for k in range(3):
            total[a][k] += counts[a][k]
        if minima[a] is not None and (least_positive[a] is None or minima[a][0] < least_positive[a][0]):
            least_positive[a] = minima[a]
    if r in (2, 16, 32) or any(t[0] for t in counts):
        print("r", r, "counts(-,0,+)", counts, "positive minima with indices", minima)
    if r == 2:
        print("r=2 mixed (i,j):value", {k: str(v) for k,v in sorted(small_example.items())})

print("fully certified deficits", passed)
print("strictly positive mixed throughout", strict_mixed)
print("strictly positive short Newton throughout", strict_short)
for a, name in enumerate(names):
    print(name, "totals(-,0,+)", total[a], "least positive", least_positive[a],
          "first negative", first_negative[a])
print("direct zeros by d<2, d=2, d>2:", zero_degrees)
print("negative full D samples:", len(actual_negatives))

@lru_cache(None)
def independent_tail(s, j):
    ans = 0
    for mu in parts[j]:
        if s-j < 1 or (mu and s-j < mu[0]):
            continue
        f, rem = divmod(fac[s], hookprod((s-j,) + mu))
        assert not rem
        ans += f*f
    return ans

for m, n, r, A, B in actual_negatives:
    def independent_product(u, v):
        return sum(independent_tail(u, j) * independent_tail(v, r-j) for j in range(r+1))
    assert (independent_product(m-1, n+1), independent_product(m, n)) == (A, B)
if actual_negatives:
    m, n, r, A, B = actual_negatives[0]
    print("independently verified counterexample (m,n,d,A,B):", (m, n, m+n-r, A, B))
```
