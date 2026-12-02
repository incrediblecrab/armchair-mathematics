```python
from fractions import Fraction
from math import factorial

def partitions(s, cap):
    if s == 0:
        yield ()
        return
    for k in range(min(s, cap), 0, -1):
        for tail in partitions(s - k, k):
            yield (k,) + tail

rows = [[1]]
prev = {(): 1}
for s in range(1, 47):
    row = [0] * (s + 1)
    curr = {}
    for shape in partitions(s, s):
        f = 0
        for j, k in enumerate(shape):
            if j + 1 == len(shape) or k > shape[j + 1]:
                parent = shape[:j] + ((k - 1,) if k > 1 else ()) + shape[j + 1:]
                f += prev[parent]
        curr[shape] = f
        row[shape[0]] += f * f
    assert sum(row) == factorial(s)
    rows.append(row)
    prev = curr
del prev, curr

def p(s, k):
    return rows[s][k] if 0 <= k <= s else 0

def certificate(m, n, d):
    left = right = pos = neg = 0
    for i in range(max(1, d - n - 1), min(m, d - 1) + 1):
        a = p(m - 1, i) * p(n + 1, d - i)
        b = p(m, i) * p(n, d - i)
        left += a
        right += b
        pos += max(a - b, 0)
        neg += max(b - a, 0)
    assert left - right == pos - neg
    return left, right, pos, neg

assert certificate(3, 4, 4) == (102, 62, 52, 12)
ranked = []
pairs = mixed = positive = zero = negative = 0
for n in range(18, 46):
    for m in range((n + 1) // 2, n):
        pairs += 1
        for d in range((m + n + 2) // 3, 3 * (m + n) // 4 + 1):
            left, right, pos, neg = certificate(m, n, d)
            mixed += pos > 0 and neg > 0
            positive += left > right
            zero += left == right
            negative += left < right
            key = (pos == 0 and neg > 0, Fraction(neg, pos) if pos else Fraction(0))
            ranked.append((key, m, n, d))

ranked.sort(key=lambda t: t[0], reverse=True)
_, m, n, d = ranked[0]

# Independently verify the four rows of the highest-ranked triple by hook lengths.
for s in {m - 1, m, n, n + 1}:
    row = [0] * (s + 1)
    fac = factorial(s)
    for shape in partitions(s, s):
        below = [0] * shape[0]
        hooks = 1
        for width in reversed(shape):
            for j in range(width):
                hooks *= width - j + below[j]
                below[j] += 1
        f, rem = divmod(fac, hooks)
        assert rem == 0
        row[shape[0]] += f * f
    assert row == rows[s]

print("pairs, triples, mixed-sign triples:", pairs, len(ranked), mixed)
print("positive, zero, negative coefficients:", positive, zero, negative)
left, right, pos, neg = certificate(m, n, d)
print("highest-ranked (m,n,d):", (m, n, d))
print("positive sum:", pos)
print("absolute negative sum:", neg)
print("left product coefficient:", left)
print("right product coefficient:", right)
print("difference:", left - right)
print("number tied at highest ratio:", sum(t[0] == ranked[0][0] for t in ranked))

def describe(t):
    (infinite, ratio), m, n, d = t
    return (m, n, d, "infinity" if infinite else f"{float(ratio):.9f}")

print("top five (m,n,d,ratio), ranked exactly:", [describe(t) for t in ranked[:5]])
print("best at selected n:", [describe(next(t for t in ranked if t[2] == s))
                              for s in (18, 25, 32, 39, 45)])
```
