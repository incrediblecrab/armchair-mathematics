```python
from fractions import Fraction
from math import comb, factorial

# Propagate f(lambda) to each shape having lambda as a corner-removal parent.
dims = {b"": 1}
incremented = [bytes([j + 1]) for j in range(51)]
P = [[1]]
for s in range(1, 51):
    nxt = {}
    for shape, f in dims.items():
        child = shape + b"\x01"
        nxt[child] = nxt.get(child, 0) + f
        for i, width in enumerate(shape):
            if i == 0 or shape[i - 1] > width:
                child = shape[:i] + incremented[width] + shape[i + 1:]
                nxt[child] = nxt.get(child, 0) + f
    dims = nxt
    row = [0] * (s + 1)
    for shape, f in dims.items():
        row[shape[0]] += f * f
    assert sum(row) == factorial(s)
    assert sum(row[1:3]) == comb(2 * s, s) // (s + 1)
    P.append(row)

def coefficient(left, right, d):
    lo = max(0, d - (len(right) - 1))
    hi = min(d, len(left) - 1)
    return sum(left[i] * right[d - i] for i in range(lo, hi + 1))

cases = []
for n in range(18, 50):
    for k in range((n + 2) // 3, 2 * n // 3 + 1):
        A = coefficient(P[n - 1], P[n + 1], 2 * k)
        B = coefficient(P[n], P[n], 2 * k)
        C = P[n - 1][k] * P[n + 1][k] - P[n][k] ** 2
        cases.append((n, k, A, B, C))

def compensation(case):
    n, k, A, B, C = case
    assert C < 0
    return Fraction(A - B - C, -C)

def describe(label, case):
    n, k, A, B, C = case
    print(label, "n =", n, "k =", k, "d =", 2*k)
    print("A =", A, "B =", B, "A-B =", A-B)
    print("equal split =", C, "other splits =", A-B-C)
    if C < 0:
        print("compensation ratio =", compensation(case))

ranked = sorted((t for t in cases if t[4] < 0), key=compensation)
failures = [t for t in cases if t[2] < t[3]]
print("Cases:", len(cases), "negative equal splits:", len(ranked),
      "negative full coefficients:", len(failures),
      "zero full coefficients:", sum(A == B for n, k, A, B, C in cases))
if failures:
    describe("First counterexample:", failures[0])
if ranked:
    describe("Least compensation:", ranked[0])
    print("Five least compensated (n,k,ratio rounded):",
          [(t[0], t[1], round(float(compensation(t)), 9)) for t in ranked[:5]])

describe("Smallest full A/B:", min(cases, key=lambda t: Fraction(t[2], t[3])))
for lo in (18, 26, 34, 42):
    band = [t for t in ranked if lo <= t[0] < lo + 8]
    print("n range", (lo, lo + 7), "negative equal splits:", len(band),
          "least compensation (n,k,ratio rounded):",
          (band[0][0], band[0][1], round(float(compensation(band[0])), 9))
          if band else None)
```
