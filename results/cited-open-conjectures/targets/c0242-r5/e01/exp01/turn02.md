```python
from math import comb

def signed_row(r, m):
    # g_r(a) = (-1)^(r+a) c_r(a), with c_r folded directly from the binomial row.
    c = [0] * m
    w = 1
    for j in range(2*r + 1):
        c[(j-r) % m] += w
        w = -w * (2*r-j) // (j+1)
    return [(-x if (r+a) % 2 else x) for a, x in enumerate(c[:m//2+1])]

def gaps(g):
    return [x-y for x, y in zip(g, g[1:])] + [2*g[-1]]

def advance(d):
    return ([d[0] + d[1]] +
            [x + 2*y + z for x, y, z in zip(d, d[1:], d[2:])] +
            [2*(d[-2] + d[-1])])

def adjacent_minors(x, y):
    return [a*d-b*c for a, b, c, d in zip(x, y, x[1:], y[1:])]

# If these gap slopes are strictly ordered, two disjoint intervals of radii
# cannot have the same slope. This can rule out a 2-against-2 cancellation.
for m in (91, 13, 21, 39, 273):
    x, y = signed_row(4096, m), signed_row(4097, m)
    dx, dy = gaps(x), gaps(y)
    assert advance(dx) == dy and min(dx) > 0 and min(dy) > 0
    gap_tests, value_tests = adjacent_minors(dx, dy), adjacent_minors(x, y)
    print("n=8194 m=", m, "positive adjacent determinants (gaps, values):",
          (sum(v > 0 for v in gap_tests), sum(v > 0 for v in value_tests)),
          "out of", (len(gap_tests), len(value_tests)))
    assert min(gap_tests) > 0 and min(value_tests) > 0

# Test the same obstruction well before h-1 = 15tm+1, independently of t.
periods = determinants = 0
for m in range(13, 514, 2):
    s = m//2
    d = [1] + [0]*s
    for _ in range(m-3):
        d = advance(d)
    e = advance(d)
    W = adjacent_minors(d, e)
    assert min(d) > 0 and min(W) > 0, (m, W.index(min(W)))
    periods += 1
    determinants += len(W)
print("At r=m-3: periods checked =", periods, "strictly positive gap determinants =", determinants)
```
