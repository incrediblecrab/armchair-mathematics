```python
from fractions import Fraction
from itertools import product
from math import comb, factorial

def staircase_counts(r, T):
    # Ideals are shifted diagrams with strict row lengths, padded with zeros.
    ideals = []
    for mask in range(1 << r):
        rows = [i for i in range(r, 0, -1) if mask & (1 << (i - 1))]
        ideals.append(tuple(rows + [0] * (r - len(rows))))
    n = len(ideals)
    pred = [[i for i, I in enumerate(ideals) if all(x <= y for x, y in zip(I, J))]
            for J in ideals]
    succ = [[] for _ in ideals]
    for j, indices in enumerate(pred):
        for i in indices:
            succ[i].append(j)
    marked = [j for j, J in enumerate(ideals) if J[0] == r]
    crossing = [[i for i in pred[j] if ideals[i][0] < r] for j in marked]

    # To assign y=s, cross from an ideal omitting y to one containing y
    # after precisely s threshold steps, leaving t-1-s steps to the full ideal.
    left = [1] + [0] * (n - 1)
    right = [0] * (n - 1) + [1]
    enter, finish, total = [], [], [0]
    for _ in range(T):
        enter.append([sum(left[i] for i in indices) for indices in crossing])
        finish.append([right[j] for j in marked])
        left = [sum(left[i] for i in indices) for indices in pred]
        right = [sum(right[j] for j in indices) for indices in succ]
        total.append(left[-1])
    q = [[]]
    for t in range(1, T + 1):
        row = [sum(x * z for x, z in zip(enter[s], finish[t - 1 - s]))
               for s in range(t)]
        assert sum(row) == total[t]
        q.append(row)
    return q

def scaled_coefficients(values):
    # Integer monomial coefficients of d! F(t), by Newton interpolation.
    d = len(values) - 1
    scale = factorial(d)
    diffs = values[:]
    newton = []
    for j in range(d + 1):
        newton.append(diffs[0] * (scale // factorial(j)))
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
    p = [newton[d]]
    for j in range(d - 1, -1, -1):
        p = ([newton[j] - j * p[0]]
             + [p[i - 1] - j * p[i] for i in range(1, len(p))]
             + [p[-1]])
    return p

def brute(r, a, t):
    lam = (r + a, *range(r, 0, -1))
    cells = [(i, j) for i, length in enumerate(lam, 1)
             for j in range(i, i + length) if i != 1 or j > r]
    ix = {c: k for k, c in enumerate(cells)}
    edges = [(ix[i, j], ix[c]) for i, j in cells
             for c in ((i + 1, j), (i, j + 1)) if c in ix]
    return sum(all(v[i] <= v[j] for i, j in edges)
               for v in product(range(t), repeat=len(cells)))

witness = None
for r in range(3, 7):
    m = r * (r + 1) // 2
    q = staircase_counts(r, m + 101)
    linears = []
    positive = zero = negative = negative_shapes = 0
    for a in range(2, 101):
        d = m + a
        scale = factorial(d)
        B = [comb(u + a - 1, a) for u in range(d + 2)]
        F = [0] + [sum(n * (B[t] - B[t - 1 - s]) for s, n in enumerate(q[t]))
                   for t in range(1, d + 2)]
        assert F[1:3] == [1, (2 * a + 1) * (1 << (r - 1))]
        p = scaled_coefficients(F[:d + 1])
        signed = sum((-1)**(k - 1) * comb(d, k) * F[k] * (scale // k)
                     for k in range(1, d + 1))
        assert p[0] == 0 and p[1] == signed and p[-1] > 0
        check = 0
        for c in reversed(p):
            check = check * (d + 1) + c
        assert check == scale * F[d + 1]
        linear = Fraction(signed, scale)
        linears.append(linear)
        positive += sum(c > 0 for c in p[1:])
        zero += sum(c == 0 for c in p[1:])
        bad = [j for j in range(1, d + 1) if p[j] < 0]
        negative += len(bad)
        negative_shapes += bool(bad)
        if bad:
            j = bad[0]
            key = (j != 1, d, r, a)
            if witness is None or key < witness[0]:
                witness = (key, r, a, d, j, Fraction(p[j], scale), F[1:d + 1])
        if (r, a) == (3, 2):
            assert F[1:4] == [brute(r, a, t) for t in (1, 2, 3)]
            print("Example r=3 a=2: F(1)..F(d) =", F[1:d + 1],
                  "; ascending coefficients of d!*F =", p)
    print("r =", r, "; shapes = 99; nonconstant coefficients (+,0,-) =",
          (positive, zero, negative), "; shapes with negatives =", negative_shapes)
    print("linear at a=2,100:", str(linears[0]), str(linears[-1]),
          "; minimum (value,a):", str(min(linears)), 2 + linears.index(min(linears)),
          "; strictly decreasing steps:", sum(x > y for x, y in zip(linears, linears[1:])),
          "of 98")
if witness is None:
    print("No negative coefficient anywhere in the specified family.")
else:
    _, r, a, d, j, c, counts = witness
    print("Witness: r,a,d,j =", (r, a, d, j), "; [t^j]F =", str(c))
    print("F(1)..F(d) =", counts)
```
