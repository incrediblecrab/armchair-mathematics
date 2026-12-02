```python
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod

def partitions(r, cap):
    if r == 0:
        yield ()
    else:
        for a in range(min(r, cap), 0, -1):
            for rest in partitions(r - a, a):
                yield (a,) + rest

def hook_data(mu):
    width = mu[0] if mu else 0
    heights = tuple(sum(a > j for a in mu) for j in range(width))
    hooks = prod(a - j + heights[j] - i - 1
                 for i, a in enumerate(mu) for j in range(a))
    return hooks, heights

tails = [[hook_data(mu) for mu in partitions(r, r)] for r in range(17)]

@cache
def b(s, r):
    # RSK: sum squared tableau counts over shapes (L, mu).
    L = s - r
    total = 0
    for hooks, heights in tails[r]:
        w = len(heights)
        if w > L:
            continue
        first_row_hooks = factorial(L - w) * prod(
            L - j + h for j, h in enumerate(heights))
        tableaux, rem = divmod(factorial(s), hooks * first_row_hooks)
        assert rem == 0
        total += tableaux**2
    return total

assert (b(5, 2), b(6, 3), b(8, 4)) == (61, 381, 17557)

def F(t, u, v):
    m = 2*t + 1 + u
    n = m + v
    return sum(b(m-1, r)*b(n+1, t-r) - b(m, r)*b(n, t-r)
               for r in range(t+1))

digest = sha256()
totals = [0, 0, 0]
least_positive = None
least_value = None
print("t | positive zero negative | zero indices (i,j) | least positive (value,i,j) | F(0,0)")
for t in range(2, 17):
    k = 2*t - 1
    grid = [[F(t, u, v) for v in range(k+1-u)] for u in range(k+1)]
    weights = [[(-1)**(i-a) * comb(i, a) for a in range(i+1)]
               for i in range(k+1)]
    C = {}
    for i in range(k+1):
        for j in range(k+1-i):
            c = sum(w*z*grid[a][h]
                    for a, w in enumerate(weights[i])
                    for h, z in enumerate(weights[j]))
            C[i, j] = c
            digest.update(f"{t},{i},{j},{c}\n".encode("ascii"))

    # Independently check Newton reconstruction beyond the interpolation grid.
    for u, v in [(a, k+1-a) for a in range(k+2)] + [(k+3, k+7)]:
        assert F(t, u, v) == sum(c*comb(u, i)*comb(v, j)
                                 for (i, j), c in C.items())

    pos = [(c, i, j) for (i, j), c in C.items() if c > 0]
    zero = [ij for ij, c in C.items() if c == 0]
    neg = [(c, i, j) for (i, j), c in C.items() if c < 0]
    counts = [len(pos), len(zero), len(neg)]
    totals = [x+y for x, y in zip(totals, counts)]
    p = min(pos, default=None)
    if p is not None:
        record = (p[0], t, p[1], p[2])
        least_positive = record if least_positive is None else min(least_positive, record)
    g = min((value, t, u, v) for u, row in enumerate(grid)
            for v, value in enumerate(row))
    least_value = g if least_value is None else min(least_value, g)
    print(t, counts, zero[:12], p, grid[0][0], sep=" | ")
    if neg:
        print("most negative Newton entries (not counterexamples):", sorted(neg)[:5])
    if g[0] < 0:
        value, _, u, v = g
        m = 2*t+1+u
        n = m+v
        print("COUNTEREXAMPLE (m,n,degree,D):", (m, n, m+n-t, value))

print("total positive, zero, negative:", totals)
print("least positive Newton coefficient (value,t,i,j):", least_positive)
print("least actual grid value (value,t,u,v):", least_value)
print("sha256 of ASCII 't,i,j,c\\n' in lexicographic index order:", digest.hexdigest())
```
