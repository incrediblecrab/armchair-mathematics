```python
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, lcm, prod
import numpy as np

def subsets(rows):
    return [s for k in range(1, len(rows) + 1) for s in combinations(rows, k)]

lower, upper = tuple(range(1, 7)), tuple(range(8, 13))
As, Bs = subsets(lower), subsets(upper)
seed = ((1, 4, 6), (8, 10, 12))
triangle = [(i, j) for i in range(1, 17) for j in range(i, 17)]

def above(c, A):
    i, j = c
    return any(a <= i and 12 - a <= j for a in A)

def below(c, B):
    i, j = c
    return any(i <= b and j <= 24 - b for b in B)

def endpoints(A, B):
    outer = [c for c in triangle if below(c, B)]
    inner = [c for c in outer if not above(c, A)]
    def parts(cells):
        return tuple(v for i in range(1, 17) if (v := sum(r == i for r, j in cells)))
    return parts(outer), parts(inner)

@cache
def interpolation(n):
    # Lagrange interpolation of R((t+6)^2), including its prefactor.
    parity = (n - 13) % 2
    m = (n - 13) // 2 + 1
    columns, denominators = [], []
    for s in range(1, m + 1):
        roots = list(range(-12, 1)) + [-6] * parity
        for u in range(1, m + 1):
            if u != s:
                roots.extend((u, -12 - u))
        assert len(roots) == n
        p = [1]
        for r in roots:
            p = [-r*p[0]] + [x-r*y for x, y in zip(p, p[1:])] + [p[-1]]
        columns.append(p)
        denominators.append(prod(s-r for r in roots))
    scale = lcm(*map(abs, denominators))
    scaled = [[x*(scale//d) for x in col] for col, d in zip(columns, denominators)]
    return scale, list(zip(*scaled))

def row_count(A, B, s):
    # Independent transfer on actual weakly increasing rows of a filling.
    prev_cols, prev = [], {(): 1}
    for i in range(1, 17):
        cols = [j for j in range(i, 17) if above((i, j), A) and below((i, j), B)]
        overlap = [(prev_cols.index(j), v) for v, j in enumerate(cols) if j in prev_cols]
        cur = {}
        for row in combinations_with_replacement(range(s), len(cols)):
            cur[row] = sum(count for old, count in prev.items()
                           if all(old[u] <= row[v] for u, v in overlap))
        prev_cols, prev = cols, cur
    return sum(prev.values())

def evaluate(p, x):
    acc = 0
    for a in reversed(p):
        acc = acc*x + a
    return acc

linear = {}
signs = [0, 0, 0]  # negative, zero, positive, excluding the constant
first_negative = None
for B in [seed[1]] + [b for b in Bs if b != seed[1]]:
    # All A for this B are ideals of the same reversed cell poset.
    cells = sorted((c for c in triangle if below(c, B) and above(c, lower)), reverse=True)
    bits = {c: 1 << k for k, c in enumerate(cells)}
    steps = [(bits[i, j], bits.get((i+1, j), 0) | bits.get((i, j+1), 0))
             for i, j in cells]
    ideals = [0]
    for bit, need in steps:
        ideals.extend([I | bit for I in ideals if I & need == need])
    index = {I: k for k, I in enumerate(ideals)}
    moves = []
    for bit, need in steps:
        test = bit | need
        src = [k for k, I in enumerate(ideals) if I & test == need]
        dst = [index[ideals[k] | bit] for k in src]
        moves.append((np.asarray(src, dtype=np.intp), np.asarray(dst, dtype=np.intp)))

    targets = [sum(bits[c] for c in cells if above(c, A)) for A in As]
    sizes = [I.bit_count() for I in targets]
    indices = [index[I] for I in targets]
    ms = [(n-13)//2 + 1 for n in sizes]
    counts = [[1] for A in As]
    vec = np.ones(len(ideals), dtype=object)
    for s in range(2, max(ms) + 2):
        # Each inclusion adds its difference in exactly one topological order.
        for src, dst in moves:
            vec[dst] += vec[src]
        for seq, k in zip(counts, indices):
            seq.append(int(vec[k]))

    for A, n, m, seq in zip(As, sizes, ms, counts):
        scale, rows = interpolation(n)
        p = [sum(x*y for x, y in zip(row, seq[:m])) for row in rows]
        assert p[0] == 0 and p[-1] > 0
        assert evaluate(p, m+1) == scale*seq[m]  # independent, unused node
        for k, a in enumerate(p[1:], 1):
            signs[1 + (a > 0) - (a < 0)] += 1
            if a < 0 and first_negative is None:
                first_negative = (A, B, endpoints(A, B), n, k, Fraction(a, scale), seq[:m])
        linear[A, B] = Fraction(p[1], scale)
        if (A, B) == seed:
            assert endpoints(A, B) == ((16,15,14,13,12,11,10,9,6,5,2,1), (10,9,8,4,3))
            assert [row_count(A, B, s) for s in (2, 3)] == seq[1:3]
            print("SEED: n, interpolation nodes, F(1..3), holdout F(m+1):",
                  n, m, seq[:3], seq[m], flush=True)
            print("SEED: [t]F, R(36), positive coefficients:",
                  linear[A, B], linear[A, B]/(6*factorial(12)), sum(a > 0 for a in p),
                  flush=True)

print("Patterns, negative/zero/positive nonconstant coefficients:", len(linear), signs)
for label, op in (("minimum", min), ("maximum", max)):
    key = op(linear, key=linear.get)
    print(label, "linear coefficient:", linear[key], "A,B row indices:", key,
          "lambda,mu:", endpoints(*key))
for side, choices in enumerate((lower, upper)):
    trend = [0, 0, 0]
    for key, x in linear.items():
        for r in choices:
            if r not in key[side]:
                nxt = list(key)
                nxt[side] = tuple(sorted((*key[side], r)))
                y = linear[tuple(nxt)]
                trend[1 + (y > x) - (y < x)] += 1
    print("Adding one endpoint to", "AB"[side], "decreases/ties/increases [t]F:", trend)
print("First negative certificate:", first_negative)
```
