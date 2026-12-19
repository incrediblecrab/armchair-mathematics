```python
from math import comb, factorial
from fractions import Fraction

def transfer(h):
    t = len(h)
    slope = sum((t + 1 - u) * v for u, v in enumerate(h, 1))
    value = 0
    out = []
    for v in h:
        value += slope
        out.append(value)
        slope -= (t + 1) * v
    return out

def scaled_coefficients(values, n):
    # Newton interpolation at 0,...,n, with n+1 held out.
    row = values[:n+1]
    differences = []
    while row:
        differences.append(row[0])
        row = [y - x for x, y in zip(row, row[1:])]
    p = [differences[n]]
    scale = 1
    for k in range(n-1, -1, -1):
        scale *= k + 1
        p = ([scale * differences[k] - k * p[0]]
             + [a - k * b for a, b in zip(p, p[1:])] + [p[-1]])
    holdout = 0
    for a in reversed(p):
        holdout = (n+1) * holdout + a
    assert holdout == factorial(n) * values[n+1]
    return p

def shape(m, b):
    lam = tuple(range(b+2*m, b-1, -2)) + (1,)
    return lam, tuple(v-3 for v in lam[:m])

def direct(m, b, t):
    lam, mu = shape(m, b)
    cells = [(i, j) for i, length in enumerate(lam)
             for j in range(i + (mu[i] if i < m else 0), i + length)]
    pred = [[q for q, (r, c) in enumerate(cells[:k])
             if (r == i and c < j) or (c == j and r < i)]
            for k, (i, j) in enumerate(cells)]
    entries = [0] * len(cells)
    def visit(k):
        if k == len(cells):
            return 1
        total = 0
        for v in range(max((entries[q] for q in pred[k]), default=0), t):
            entries[k] = v
            total += visit(k+1)
        return total
    return visit(0)

def run():
    M, B = 32, 40
    sample = []
    checked = nonconstant = zeros = 0
    for b in range(4, B+1):
        values = [[0] for _ in range(M+1)]
        for t in range(1, b+3*M+3):
            h = [t * comb(s+b-3, b-2) - 2 * comb(s+b-3, b-1)
                 for s in range(1, t+1)]
            h = transfer(h)
            for m in range(1, M+1):
                h = transfer(h)
                if t <= b+3*m+2:
                    values[m].append(h[0])
        for m in range(1, M+1):
            n = b+3*m+1
            if m <= 3 and b <= 6:
                for t in (1, 2, 3):
                    assert values[m][t] == direct(m, b, t), (m, b, t)
            p = scaled_coefficients(values[m], n)
            assert p[0] == 0 and p[-1] > 0
            linear = Fraction(p[1], factorial(n))
            expected = Fraction(2 * factorial(m+1) * factorial(b+m-1),
                                factorial(b+2*m+1))
            assert linear == expected, (m, b, linear, expected)
            for d, a in enumerate(p[1:], 1):
                if a < 0:
                    lam, mu = shape(m, b)
                    print("NEGATIVE: m,b,d =", (m, b, d),
                          "coefficient =", Fraction(a, factorial(n)),
                          "lambda =", lam, "mu =", mu)
                    return
            checked += 1
            nonconstant += n
            zeros += p[1:].count(0)
            if (m,b) in {(1,4), (2,4), (3,4), (8,10), (32,40)}:
                sample.append((m,b,linear))
            if (m,b) == (1,4):
                print("m=1,b=4: n! times coefficients, ascending =", p,
                      "; counts at t=0..4 =", values[m][:5], flush=True)
    print("rectangle m=1..%d, b=4..%d:" % (M,B), checked, "shapes;",
          nonconstant, "nonconstant coefficients;", zeros, "zeros; no negatives")
    print("exact sample [t] coefficients:", sample)

run()
```
