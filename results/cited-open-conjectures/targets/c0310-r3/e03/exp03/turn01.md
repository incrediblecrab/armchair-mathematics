```python
from functools import cache
from itertools import combinations
from math import factorial, prod

def exact_div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

@cache
def f(n, t):
    return prod(h + (n + 1 - h) * t for h in range(1, n + 1))

def prefix(r, q, t):
    A = [[f(i + j, t) for j in range(q)] for i in range(r)]
    steps = []
    prev = 1
    for k in range(q):
        pivot = A[k][k]
        assert pivot != 0
        col = [A[i][k] for i in range(k + 1, r)]
        steps.append((pivot, prev, col))
        for i, u in enumerate(col, k + 1):
            for j in range(k + 1, q):
                A[i][j] = exact_div(pivot * A[i][j] - u * A[k][j], prev)
        prev = pivot
    return prev, steps

def H(r, q, tail, t):
    detA, steps = prefix(r, q, t)
    cols = []
    for j in tail:
        v = [f(i + j, t) for i in range(r)]
        for k, (pivot, prev, col) in enumerate(steps):
            for i, u in enumerate(col, k + 1):
                v[i] = exact_div(pivot * v[i] - u * v[k], prev)
        cols.append(v[q:])

    # The remaining columns form det(A) times the Schur complement.
    if len(cols) == 2:
        (a, b), (c, d) = cols
        return exact_div(a*d - b*c, detA)
    (a, b, c), (d, e, g), (h, i, j) = cols
    return exact_div(a*(e*j - g*i) - d*(b*j - c*i) + h*(b*g - c*e), detA**2)

def interpolate(values):
    diffs = values[:]
    newton = []
    for k in range(len(values)):
        newton.append(exact_div(diffs[0], factorial(k)))
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
    p = [newton[-1]]
    for k in range(len(newton) - 2, -1, -1):
        p = ([newton[k] - k*p[0]]
             + [p[j-1] - k*p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

for r, q, tail in [(11, 9, (41, 42)), (16, 13, (29, 46, 63))]:
    J = (*range(q), *tail)
    D = sum(range(r)) + sum(J)
    p = interpolate([H(r, q, tail, t) for t in range(D + 1)])
    endpoint = prod(factorial(j) for j in J) * prod(b-a for a, b in combinations(J, 2))
    assert p[0] == endpoint and p == p[::-1]
    check = 0
    for c in reversed(p):
        check = check*(D + 1) + c
    assert check == H(r, q, tail, D + 1)
    lo = min(p)
    print("r =", r, "J =", J, "D =", D, "positive =", sum(c > 0 for c in p))
    print("minimum =", lo, "at k =", [k for k, c in enumerate(p) if c == lo])
    print("strict increases to middle =", sum(p[k-1] < p[k] for k in range(1, D//2 + 1)),
          "of", D//2, flush=True)
```
