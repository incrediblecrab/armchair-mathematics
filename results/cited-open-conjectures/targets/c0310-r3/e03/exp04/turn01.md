```python
from math import factorial, gcd, prod
from itertools import combinations
from time import monotonic
import sys

sys.set_int_max_str_digits(0)

def exact_div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

def minors_at(r, grid, a, b):
    # Square determinant, or every one-column deletion in increasing column order.
    w = len(grid)
    ns = {i + j for i in range(r) for j in grid}
    c = {n: prod(h*a + (n+1-h)*b for h in range(1, n+1)) for n in ns}
    A = [[c[i+j] for j in grid] for i in range(r)]
    scales = [gcd(*(row[j] for row in A)) for j in range(w)]
    scale = prod(scales)
    A = [[exact_div(v, s) for v, s in zip(row, scales)] for row in A]
    prev = 1
    for k in range(r-1):
        p = A[k][k]
        assert p != 0
        for i in range(k+1, r):
            u = A[i][k]
            for j in range(k+1, w):
                A[i][j] = exact_div(p*A[i][j] - u*A[k][j], prev)
        prev = p
    det = A[-1][r-1]
    if w == r:
        return {None: scale*det}
    assert w == r+1 and det != 0
    # Back substitution gives det times the solution for the extra column.
    x = [0]*r
    for i in reversed(range(r)):
        x[i] = exact_div(det*A[i][r] - sum(A[i][j]*x[j] for j in range(i+1, r)), A[i][i])
    out = {grid[i]: (-1)**(r-1-i)*x[i]*(scale//scales[i]) for i in range(r)}
    out[grid[-1]] = det*(scale//scales[-1])
    return out

def coefficients(D, values):
    m, e = divmod(D, 2)
    v = values[:m+1]
    for width in range(1, m+1):
        for i in range(m, width-1, -1):
            v[i] = exact_div(v[i]-v[i-1], width*(2*i-width+1))
    # Newton coefficients at x_i=i(i+1) to monomial coefficients of Q.
    q = [v[-1]]
    for i in reversed(range(m)):
        x = i*(i+1)
        q = ([v[i]-x*q[0]] +
             [q[k-1]-x*q[k] for k in range(1, len(q))] + [q[-1]])
    # At step j, multiply by (1-t)^2 and add q_j*t^j.
    h = [q[0]]
    for j in range(1, m+1):
        u = [0, 0] + h + [0, 0]
        h = [u[k+2]-2*u[k+1]+u[k] for k in range(len(h)+2)]
        h[j] += q[j]
    if e:
        h = [s+t for s, t in zip(h+[0], [0]+h)]
    assert len(h) == D+1 and h == h[::-1]
    return h

def sweep(r, grid, deletions):
    start = monotonic()
    grid = tuple(grid)
    cols = {d: tuple(j for j in grid if j != d) for d in deletions}
    degrees = {d: r*(r-1)//2 + sum(J) for d, J in cols.items()}
    vals = {d: [] for d in deletions}
    for z in range(max(degrees.values())//2 + 1):
        dets = minors_at(r, grid, z+1, z)
        for d, D in degrees.items():
            if z <= D//2:
                vals[d].append(exact_div(dets[d], (2*z+1)**(D%2)))
    at_one = minors_at(r, grid, 1, 1)
    count = 0
    for d, J in cols.items():
        D = degrees[d]
        h = coefficients(D, vals[d])
        edge = prod(factorial(j) for j in J)*prod(v-u for u, v in combinations(J, 2))
        assert h[0] == edge and sum(h) == at_one[d]
        neg = [k for k, v in enumerate(h) if v < 0]
        print("r, first, stride, deletion, D, positive, zero, negative, nonincreasing steps before middle:",
              r, grid[0], grid[1]-grid[0], d, D, sum(v>0 for v in h), h.count(0),
              len(neg), sum(h[k]<=h[k-1] for k in range(1, D//2+1)), flush=True)
        if neg:
            k = neg[0]
            print("COUNTEREXAMPLE: I =", tuple(range(r)), "J =", J,
                  "a exponent =", D-k, "b exponent =", k, "coefficient =", h[k], flush=True)
            return count, True
        if r == 11 and d == 10:
            print("puncture 10: [a^89 b^88] =", h[88], flush=True)
        count += len(h)
    print("elapsed seconds:", round(monotonic()-start, 2), flush=True)
    return count, False

punctured = tuple(range(0, 23, 2))
cases = [
    (3, (32, 64, 96), [None]),
    (11, punctured, [10] + [j for j in punctured if j != 10]),
    (12, range(32, 32+2*12, 2), [None]),
    (12, range(32, 32+3*12, 3), [None]),
    (11, range(121, 121+3*11, 3), [None]),
]
total = 0
for r, grid, deletions in cases:
    n, found = sweep(r, grid, deletions)
    total += n
    if found:
        break
else:
    print("Completed all cases; strictly positive coefficients:", total)
```
