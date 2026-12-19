```python
from fractions import Fraction

first, last = 61, 1024
offsets = (-479, 5)
limit = 75 * last + 5

def divide(x, r):
    for i in range(r, len(x)):
        x[i] += x[i - r]

# At each checkpoint, base represents 1/Q_{m-j}.
base = [1] + [0] * limit
r = 0
rows = {d: [] for d in offsets}
for n in range(first, last + 1):
    m = 5 * n
    a, b = 2 * m - 1, 3 * m - 1
    terms = {d: [0, 0, 0] for d in offsets}
    for j in (2, 1, 0):
        while r < m - j:
            r += 1
            divide(base, r)
        w = 5 * m * j + j * (j + 1) // 2
        x = base[:15 * m + 5 - w + 1]
        for s in (*range(1, j + 1), a, b):
            divide(x, s)
        for d in offsets:
            L = 15 * m + d - w
            assert 2 <= L < len(x) and 15 * m + d < 15 * m + 6
            terms[d][j] = x[L] - 2 * x[L - 1] + x[L - 2]
    for d, (B0, B1, B2) in terms.items():
        t = 15 * m + d
        gain = B0 + B2
        coeff = gain - B1
        if n == first or coeff <= 0:
            print("certificate (n,t,B0,B1,B2,coefficient):",
                  (n, t, B0, B1, B2, coeff), flush=True)
        assert gain > 0 and B1 > 0
        rows[d].append((n, coeff, Fraction(B1, gain)))

for d, data in rows.items():
    peak = max(data, key=lambda row: row[2])
    least = min(data, key=lambda row: row[1])
    print("offset, tested, negative, zero:", d, len(data),
          sum(c < 0 for _, c, _ in data), sum(c == 0 for _, c, _ in data))
    print("minimum coefficient (n,value):", least[:2])
    print("largest B1/(B0+B2) (n,exact ratio):", peak[0], str(peak[2]))
    print("steps not strictly decreasing in loss/gain:",
          sum(y[2] >= x[2] for x, y in zip(data, data[1:])))
    for n, _, ratio in data:
        if n in (61, 128, 256, 512, 1024):
            # Exact e such that 10^e <= gain/loss < 10^(e+1).
            q = ratio.denominator // ratio.numerator
            if q:
                print("n, floor(log10(gain/loss)):", n, len(str(q)) - 1)
```
