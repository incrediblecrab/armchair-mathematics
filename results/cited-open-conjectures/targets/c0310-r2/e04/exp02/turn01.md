```python
from collections import Counter
from itertools import combinations, permutations
from math import factorial, prod

lam = (8, 8, 4, 4, 0, 0)
mu = (9, 9, 5, 5, 1, 1)
I = tuple(range(6))
rearrangements = set(permutations(mu))
shapes = {tuple(sorted((x+y for x, y in zip(lam, v)), reverse=True))
          for v in rearrangements}

def lr(nu):
    if any(x > y for x, y in zip(lam, nu)):
        return 0
    cells = [(r, c) for r in I for c in reversed(range(lam[r], nu[r]))]
    grid = [[0] * nu[0] for _ in I]
    used = [0] * 6

    def fill(p):
        if p == len(cells):
            return int(tuple(used) == mu)
        r, c = cells[p]
        lo = 1 + (grid[r-1][c] if r else 0)
        hi = grid[r][c+1] if c+1 < nu[r] else r+1
        total = 0
        for x in range(lo, hi+1):
            h = x-1
            if used[h] == mu[h] or (h and used[h] == used[h-1]):
                continue
            grid[r][c] = x
            used[h] += 1
            total += fill(p+1)
            used[h] -= 1
        grid[r][c] = 0
        return total

    return fill(0)

candidates = {}
for nu in sorted(shapes):
    m = lr(nu)
    J = tuple(i+x for i, x in enumerate(reversed(nu)))
    if m > 0 and J[-1] > 12:
        candidates[J] = m

print("rearrangements, distinct shapes, retained:",
      len(rearrangements), len(shapes), len(candidates))
print("LR multiplicity histogram:", sorted(Counter(candidates.values()).items()))

D = 84
N = max(J[-1] for J in candidates) + I[-1]
assert all(sum(I) + sum(J) == D for J in candidates)
C = [[prod(h + (n+1-h)*t for h in range(1, n+1)) for n in range(N+1)]
     for t in range(D+2)]

def det(A):
    prev = sign = 1
    for k in range(len(A)-1):
        p = next((i for i in range(k, len(A)) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1, len(A)):
            for j in range(k+1, len(A)):
                v = A[i][j]*pivot - A[i][k]*A[k][j]
                A[i][j], rem = divmod(v, prev)
                assert rem == 0
        prev = pivot
    return sign*A[-1][-1]

def interpolate(values):
    newton = []
    for s in range(len(values)):
        q, rem = divmod(values[0], factorial(s))
        assert rem == 0
        newton.append(q)
        values = [b-a for a, b in zip(values, values[1:])]
    p = [newton[-1]]
    for s in reversed(range(len(newton)-1)):
        p = ([newton[s]-s*p[0]] +
             [p[k-1]-s*p[k] for k in range(1, len(p))] + [p[-1]])
    return p

def evaluate(p, t):
    v = 0
    for x in reversed(p):
        v = v*t+x
    return v

signs = Counter()
increasing = 0
smallest = None
negative = []
for J, mult in sorted(candidates.items()):
    values = [det([[row[i+j] for j in J] for i in I]) for row in C]
    p = interpolate(values[:D+1])
    assert all(evaluate(p, t) == v for t, v in enumerate(values))
    assert p == p[::-1]
    assert p[0] == prod(factorial(j) for j in J)*prod(v-u for u, v in combinations(J, 2))
    increasing += all(p[k] < p[k+1] for k in range(D//2))
    for k, x in enumerate(p):
        signs[(x > 0)-(x < 0)] += 1
        item = (x, J, k)
        if smallest is None or item < smallest:
            smallest = item
        if x < 0:
            negative.append((I, J, k, x))
    if J in ((1, 2, 11, 12, 21, 22), (9, 10, 11, 12, 13, 14)):
        print("J, LR, c_0, c_42:", J, mult, p[0], p[42])

print("ordinary coefficients (negative, zero, positive):", tuple(signs[s] for s in (-1, 0, 1)))
print("minors strictly increasing to midpoint:", increasing)
print("global minimum (coefficient, J, k):", smallest)
print("first negative (I, J, k, coefficient):", next(iter(negative), None))
```
