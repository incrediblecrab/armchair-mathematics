```python
from math import comb, factorial
from fractions import Fraction

MAX_D = 8 * 9 // 2 + 60
fact = [factorial(k) for k in range(MAX_D + 1)]
falling = [[1]]
for k in range(MAX_D):
    p = falling[-1]
    falling.append([a - k * b for a, b in zip([0] + p, p + [0])])

def newton(values):
    row = values[:]
    out = []
    while row:
        out.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    return out

def scaled_coefficients(deltas):
    d = len(deltas) - 1
    out = [0] * (d + 1)
    for k, v in enumerate(deltas):
        scale = v * (fact[d] // fact[k])
        for j, a in enumerate(falling[k]):
            out[j] += scale * a
    return out

def marked_triangle(r, Q):
    cells = [(i, j) for i in range(2, r + 2) for j in range(i, r + 2)]
    bit = {c: 1 << k for k, c in enumerate(cells)}
    y = bit[2, r + 1]
    ideals = []
    for subset in range(1 << r):
        parts = [v for v in range(r, 0, -1) if subset & (1 << (v - 1))]
        ideals.append(sum(bit[i, j] for i, length in enumerate(parts, 2)
                          for j in range(i, i + length)))
    below = [[h for h, J in enumerate(ideals) if J & I == J] for I in ideals]
    above = [[h for h, J in enumerate(ideals) if J & I == I] for I in ideals]
    L = [[int(I == 0) for I in ideals]]
    H = [[int(I == (1 << len(cells)) - 1) for I in ideals]]
    for _ in range(Q):
        L.append([sum(map(L[-1].__getitem__, hs)) for hs in below])
        H.append([sum(map(H[-1].__getitem__, hs)) for hs in above])
    marked = [h for h, I in enumerate(ideals) if I & y]
    A = [[]]
    for q in range(1, Q + 1):
        cumulative = [0]
        for s in range(1, q + 1):
            left, right = L[s], H[q - s]
            cumulative.append(sum(left[h] * right[h] for h in marked))
        A.append([b - a for a, b in zip(cumulative, cumulative[1:])])
        assert min(A[q]) >= 0 and sum(A[q]) == L[q][-1] == H[q][0]
    return A, [v[-1] for v in L]

tested = negative = zero_nonconstant = positive = formula_matches = 0
first_bad = None
for r in range(3, 9):
    m = r * (r + 1) // 2
    Q = m + 61
    A, triangle = marked_triangle(r, Q)
    D0 = Fraction(1)
    for i in range(1, r + 1):
        for j in range(i + 2, r + 1):
            D0 *= Fraction(i + j - 2, i + j - 1)
    linear = []
    for w in range(2, 61):
        d = m + w
        chain = [comb(k + w - 1, w) for k in range(d + 2)]
        E = [sum(count * chain[q - s] for s, count in enumerate(A[q], 1))
             for q in range(d + 2)]
        F = [triangle[q] * chain[q] - E[q] for q in range(d + 2)]
        e, f = newton(E[:-1]), newton(F[:-1])
        for delta, check in ((e, E[-1]), (f, F[-1])):
            assert sum(v * comb(d + 1, k) for k, v in enumerate(delta)) == check
        c = scaled_coefficients(f)
        assert c[0] == 0 and c[-1] > 0 and sum(c) == fact[d]
        e1 = sum(Fraction((-1)**(k-1) * e[k], k) for k in range(1, d + 1))
        f1 = Fraction(c[1], fact[d])
        assert e1 == -f1
        predicted = D0 * comb(2*r - 2, r - 1) * Fraction(
            factorial(w + r - 2) * factorial(r), factorial(w + 2*r - 1))
        formula_matches += (f1 == predicted)
        tested += 1
        linear.append(f1)
        negative += sum(v < 0 for v in c[1:])
        zero_nonconstant += c[1:].count(0)
        positive += sum(v > 0 for v in c[1:])
        if first_bad is None and min(c) < 0:
            j = next(j for j, v in enumerate(c) if v < 0)
            first_bad = (r, w, j, str(Fraction(c[j], fact[d])), E[:-1], F[:-1])
        if (r, w) == (3, 2):
            print("Example r=3 w=2: E(0..d) =", E[:-1], "F(0..d) =", F[:-1],
                  "[t]E =", e1, "[t]F =", f1)
    print("r =", r, "[t]F at w=2,60:", str(linear[0]), str(linear[-1]),
          "strictly decreasing:", all(a > b for a, b in zip(linear, linear[1:])))
print("Shapes:", tested, "nonconstant coefficients (negative, zero, positive):",
      (negative, zero_nonconstant, positive), "linear formula matches:", formula_matches)
print("First counterexample:", first_bad)
```
