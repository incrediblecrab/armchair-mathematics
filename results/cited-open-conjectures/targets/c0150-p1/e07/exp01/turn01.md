```python
from fractions import Fraction
from functools import cache
from math import comb, lcm

@cache
def path(n):
    return () if n == 1 else (path(n - 1),)

def tree(d, a, b, c, e):
    right = (path(c), path(e))
    for _ in range(d - 1):
        right = (right,)
    return (path(a), path(b), right)

def reciprocal_pair(A, B, k):
    # Integer coefficients of 2^(n-1) R: an equal-height edge weighs
    # 2 and an unequal-height edge weighs 1.
    @cache
    def visit(v):
        children = [visit(c) for c in v]
        rows = []
        for h in range(k + 1):
            d = k - h
            p = [1]
            for child, total in children:
                b = [total[j] + child[h][j] for j in range(d + 1)]
                out = [0] * (d + 1)
                for i, x in enumerate(p):
                    if x:
                        for j in range(d - i + 1):
                            out[i + j] += x * b[j]
                p = out
            rows.append([0] * h + p + [0] * (d + 1 - len(p)))
        return rows, list(map(sum, zip(*rows)))
    a, b = visit(A)[1], visit(B)[1]
    visit.cache_clear()
    return a, b

def pole_pair(A, B, k):
    # Set u=L*t to compute G=u^n F(1-u) with integer arithmetic.
    # A closed forest component of size s=i+1 contributes
    # (-u)^i * u/(1-(1-u)^s). W[i] omits the initial factor t^i.
    L = lcm(*range(1, k + 2))
    W = []
    for i in range(k + 1):
        s = i + 1
        den = [(-L)**j * comb(s, j + 1) // s
               for j in range(min(i, k - i) + 1)]
        row = [(-L)**i // s]
        for j in range(1, k - i + 1):
            row.append(-sum(den[h] * row[j-h]
                            for h in range(1, min(j, len(den)-1) + 1)))
        W.append(row)

    @cache
    def visit(v):
        # (i,j): open root component has i edges; closed components
        # contribute degree j in t. Closing the root costs >= i degrees.
        p = {(0, 0): 1}
        for c in v:
            opened, closed = visit(c)
            opts = {(0, j): x for j, x in enumerate(closed) if x}
            opts.update({(i+1, j): x for (i, j), x in opened.items()
                         if i + j < k})
            out = {}
            for (i, j), x in p.items():
                for (a, b), y in opts.items():
                    if i + j + a + b <= k:
                        key = (i+a, j+b)
                        out[key] = out.get(key, 0) + x*y
            p = out
        closed = [0] * (k + 1)
        for (i, j), x in p.items():
            for h in range(k - i - j + 1):
                closed[i+j+h] += x * W[i][h]
        return p, closed

    a, b = visit(A)[1], visit(B)[1]
    visit.cache_clear()
    return [Fraction(x-y, L**j) for j, (x, y) in enumerate(zip(a, b))]

print("m n first_R_degree delta_R first_G_difference_through_m+3")
for m in range(1, 25):
    n = 5*m + 6
    A = tree(m, m, m+1, m+2, m+2)
    B = tree(*([m+1]*5))
    a, b = reciprocal_pair(A, B, m+1)
    r = [Fraction(x-y, 2**(n-1)) for x, y in zip(a, b)]
    g = pole_pair(A, B, m+3)
    rgap = next(((i, x) for i, x in enumerate(r) if x), None)
    ggap = next(((i, str(x)) for i, x in enumerate(g) if x), None)
    print(m, n, rgap[0] if rgap else None, str(rgap[1]) if rgap else None,
          ggap, flush=True)
    assert rgap == (m+1, -Fraction(3, 4)**m / 16)
    assert not any(g[:m+3])
```
