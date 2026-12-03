```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm

@cache
def laplace_plan(r, k):
    old = {s: i for i, s in enumerate(combinations(range(r), k-1))}
    return [[(row, old[s[:p] + s[p+1:]], (-1)**(k-1-p))
             for p, row in enumerate(s)] for s in combinations(range(r), k)]

def append_column(minors, col, plan):
    return [sum(sign * minors[p] * col[i] for i, p, sign in terms)
            for terms in plan]

def direct_counts(c, r, a, b):
    mu = (c-2, c-3, c-a-3, c-a-4, c-b-5, c-b-6) + (0,)*(r-6)
    starts = [i+1+m for i, m in enumerate(mu)]
    cells = {(i, j) for i, s in enumerate(starts, 1) for j in range(s, c+1)}
    d = len(cells)

    # Cut just before column r. The retained rows form an ordinary skew shape.
    beta = [max(r, s)-1 for s in starts]
    assert beta == sorted(beta, reverse=True)
    first = next(i for i, s in enumerate(starts) if s < r)
    strip = {(i, r-1) for i in range(first+1, r)}
    if r == 9:
        strip.add((7, 7))
    assert strip == {(i, j) for i, j in cells if j < r}
    m = [[c-beta[j]-i+j for i in range(r)] for j in range(r)]
    plans = [laplace_plan(r, j+1) for j in range(r)]

    def count(t):
        # Column j of the flagged path determinant when the unshifted
        # lower bound for row j is h. Upper bound before shifting is t.
        def extend(prefix, j, h):
            n = c-beta[j]+t-h
            col = [comb(n, u) if 0 <= u <= n else 0 for u in m[j]]
            return append_column(prefix, col, plans[j])

        fixed = [1]
        for j in range(first):
            fixed = extend(fixed, j, 1)
        prefixes = [fixed]*(t+1)

        # Labels in column r-1 increase weakly. For r=9, the deleted
        # cell (7,7) has exactly h choices given the label h at (7,8).
        for j in range(first, r-2):
            new = [[0]*len(plans[j])]
            for h in range(1, t+1):
                v = extend(prefixes[h], j, h)
                weight = h if r == 9 and j == 6 else 1
                new.append([x + weight*y for x, y in zip(new[-1], v)])
            prefixes = new

        # The last deleted label bounds both final rows at column r.
        total = 0
        for h in range(1, t+1):
            v = extend(prefixes[h], r-2, h)
            total += extend(v, r-1, h)[0]
        return total

    return [0] + [count(t) for t in range(1, d+2)]

slopes = {}
positive = ncoeff = 0
for c, r, a, b in product((15, 16, 17), (8, 9), (3, 4), (6, 7)):
    values = direct_counts(c, r, a, b)
    d = len(values)-2
    v = values
    C = []
    for _ in range(d+1):
        C.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    assert v == [0] and C[1] == 1 and C[d] > 0
    slope = sum(Fraction((-1)**(j-1)*C[j], j) for j in range(1, d+1))
    slopes[c, r, a, b] = slope

    scaled = [0]*(d+1)
    falling = [1]
    den = factorial(d)
    for j in range(d+1):
        factor = C[j]*(den//factorial(j))
        for i, z in enumerate(falling):
            scaled[i] += factor*z
        falling = [x-j*y for x, y in zip([0]+falling, falling+[0])]
    assert Fraction(scaled[1], den) == slope and scaled[0] == 0
    positive += sum(x > 0 for x in scaled)
    ncoeff += d
    if min(scaled) < 0:
        print("COUNTEREXAMPLE", (c, r, a, b), "C =", C, flush=True)
    if (c, r, a, b) == (17, 9, 4, 7):
        print("Closest case: Omega(0..3)", values[:4],
              "C_1..C_3", C[1:4], "C_d", C[-1], flush=True)

print("Independent determinant slopes: (c,r), common denominator,",
      "numerators for (a,b)=(3,6),(3,7),(4,6),(4,7)")
for c, r in product((15, 16, 17), (8, 9)):
    vals = [slopes[c,r,a,b] for a,b in product((3,4), (6,7))]
    D = lcm(*(x.denominator for x in vals))
    print((c,r), D, [int(D*x) for x in vals])
print("Positive nonconstant coefficients:", positive, "/", ncoeff)
```
