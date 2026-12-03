```python
from fractions import Fraction
from itertools import product
from math import comb, factorial

def attachment_table(C, limit):
    # An ideal is given by its row-prefix lengths. A nonempty lower
    # prefix needs the cell above its last cell, one offset farther right.
    ideals = [u for u in product(*(range(c + 1) for c in C))
              if all(v == 0 or w > v for w, v in zip(u, u[1:]))]
    empty = ideals.index((0,) * len(C))
    full = ideals.index(C)
    below = [[i for i, u in enumerate(ideals) if all(a <= b for a, b in zip(u, v))]
             for v in ideals]
    above = [[] for _ in ideals]
    for j, sub in enumerate(below):
        for i in sub:
            above[i].append(j)

    fwd = [[int(i == empty) for i in range(len(ideals))]]
    back = [[int(i == full) for i in range(len(ideals))]]
    for _ in range(limit):
        fwd.append([sum(fwd[-1][i] for i in sub) for sub in below])
        back.append([sum(back[-1][j] for j in sup) for sup in above])

    post = [j for j, v in enumerate(ideals) if v[0] == C[0]]
    pre = [[i for i in below[j] if ideals[i][0] < C[0]] for j in post]
    enter = [[sum(fwd[y][i] for i in sub) for sub in pre] for y in range(limit)]
    H = [[]]
    for t in range(1, limit + 1):
        H.append([sum(a * back[t-1-y][j] for a, j in zip(enter[y], post))
                  for y in range(t)])
        assert sum(H[t]) == fwd[t][full] == back[t][empty]
    assert sum(H[2]) == len(ideals)
    return H

def scaled_coefficients(values, m):
    # Return coefficients of m! F(t), in ascending power order.
    diff = values[:m+1]
    newton = []
    while diff:
        newton.append(diff[0])
        diff = [b-a for a, b in zip(diff, diff[1:])]
    assert sum(comb(m+1, k)*a for k, a in enumerate(newton)) == values[m+1]
    scale = factorial(m)
    p = [newton[m]]
    for k in range(m-1, -1, -1):
        p = [a-k*b for a, b in zip([0]+p, p+[0])]
        p[0] += newton[k] * (scale // factorial(k))
    assert p[0] == 0 and p[-1] > 0 and sum(p) == scale
    return p

best = None
for C in [(6,4,2), (7,4,3,1), (8,5,3,1)]:
    limit = sum(C) + 97
    H = attachment_table(C, limit)
    totals = list(map(sum, H))
    linear = []
    bad_shapes = negative = zero_nonconstant = positive = 0
    for L in range(2, 97):
        m = sum(C) + L
        rows = [comb(s+L-1, L) for s in range(m+2)]
        values = [0] + [
            totals[t]*rows[t] - sum(h*rows[t-1-y] for y, h in enumerate(H[t]))
            for t in range(1, m+2)]
        p = scaled_coefficients(values, m)
        linear.append(Fraction(p[1], factorial(m)))
        bad = [k for k in range(1, m+1) if p[k] < 0]
        bad_shapes += bool(bad)
        negative += len(bad)
        zero_nonconstant += p[1:].count(0)
        positive += sum(a > 0 for a in p[1:])
        if bad:
            k = bad[0]
            key = (m, k, C, L)
            if best is None or key < best[0]:
                best = (key, Fraction(p[k], factorial(m)), values[:m+1], values[m+1])

    print("C", C, "shapes", len(linear), "bad_shapes", bad_shapes,
          "nonconstant signs (+,0,-)", (positive, zero_nonconstant, negative))
    print("forbidden linear coefficient at L=2,12,48,96:",
          [(L, str(-linear[L-2])) for L in (2,12,48,96)])
    print("forbidden linear steps (increase,equal,decrease):",
          tuple(sum((b < a, b == a, b > a)[i] for a,b in zip(linear,linear[1:]))
                for i in range(3)))
    print("minimum valid linear coefficient", str(min(linear)),
          "at L", linear.index(min(linear))+2)
if best is not None:
    (m, k, C, L), coeff, counts, extra = best
    print("HIT: lambda", (C[0]+L,)+C, "mu", (C[0],),
          "C", C, "L", L, "degree", m, "power", k, "coefficient", coeff)
    print("F(0)..F(m):", counts)
    print("F(m+1):", extra)
else:
    print("NO HIT in all 285 shapes")
```
