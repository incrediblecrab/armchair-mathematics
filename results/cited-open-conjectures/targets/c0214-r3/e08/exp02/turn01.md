```python
from fractions import Fraction
from math import comb, factorial

def sd(parts):
    return {(i, i + k) for i, n in enumerate(parts, 1) for k in range(n)}

inner = sd((9, 8, 5))
shapes = {(L, g): sd((L, 9, 8, 6 + g, 5, 2)) - inner
          for L in (10, 11, 12) for g in (0, 1)}
cells = sorted(shapes[12, 1])
bit = {p: 1 << k for k, p in enumerate(cells)}

# A sublevel set of a filling must contain every earlier cell in its row and column.
ideals = [0]
for i, j in cells:
    required = sum(bit[a, b] for a, b in cells
                   if (a == i and b < j) or (b == j and a < i))
    ideals += [m | bit[i, j] for m in ideals if m & required == required]

index = {m: k for k, m in enumerate(ideals)}
assert ideals == sorted(index)
pred = [[i for i in range(k) if ideals[i] & m == ideals[i]]
        for k, m in enumerate(ideals)]
end = {key: index[sum(bit[p] for p in shape)] for key, shape in shapes.items()}

counts = {key: [] for key in shapes}
prev = [int(m == 0) for m in ideals]
for j in range(1, len(cells) + 1):
    prev = [sum(prev[i] for i in indices) for indices in pred]
    for key, k in end.items():
        if j <= len(shapes[key]):
            counts[key].append(prev[k])
        else:
            assert prev[k] == 0

slopes = {}
for key, cs in counts.items():
    d = len(cs)
    s = sum(Fraction((-1)**(j - 1) * c, j) for j, c in enumerate(cs, 1))
    slopes[key] = s
    coeff = [Fraction(0)] * (d + 1)
    fall = [1]
    for j, c in enumerate(cs, 1):
        nxt = [0] * (j + 1)
        for k, v in enumerate(fall):
            nxt[k] -= (j - 1) * v
            nxt[k + 1] += v
        fall = nxt
        for k, v in enumerate(fall):
            coeff[k] += Fraction(c * v, factorial(j))
    assert cs[0] == 1 and cs[1] + 2 == len(pred[end[key]]) + 1
    assert coeff[0] == 0 and coeff[1] == s and sum(coeff) == 1
    print(key, "d =", d, "ideals =", cs[1] + 2, "slope =", s,
          "nonpositive nonconstant coefficients =",
          [(k, str(v)) for k, v in enumerate(coeff) if k and v <= 0])
    print("C_1 through C_d:", cs)

for L in (10, 11, 12):
    actual = slopes[L, 1] - slopes[L, 0]
    integral = 3 * sum((-1)**h * comb(8, h) *
                       (Fraction(1, L - 2 + h) - Fraction(2, L - 1 + h))
                       for h in range(9))
    print("L =", L, "chain difference =", actual,
          "integral =", integral, "match =", actual == integral)
```
