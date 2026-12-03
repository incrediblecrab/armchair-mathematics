```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, lcm, prod

def times_linear(p, a, b=1):
    out = [0] * (len(p) + 1)
    for i, c in enumerate(p):
        out[i] += a*c
        out[i+1] += b*c
    return out

def evaluate(p, x):
    acc = 0
    for c in reversed(p):
        acc = acc*x + c
    return acc

def interpolate(x, y):
    dd = y.copy()
    for j in range(1, len(x)):
        for i in range(len(x)-1, j-1, -1):
            dd[i] = (dd[i] - dd[i-1]) / (x[i] - x[i-j])
    p = [dd[-1]]
    for i in reversed(range(len(x)-1)):
        p = times_linear(p, -x[i])
        p[0] += dd[i]
    return p

def direct_three_color_count(cells, b):
    # Count fillings with entries 0,1,2 by rows, independently of ideal chains.
    states, prev = {(): 1}, []
    for i in range(1, b+1):
        cols = [j for r, j in cells if r == i]
        overlap = [(prev.index(j), q) for q, j in enumerate(cols) if j in prev]
        states = {
            row: sum(n for old, n in states.items()
                     if all(old[p] <= row[q] for p, q in overlap))
            for row in combinations_with_replacement(range(3), len(cols))
        }
        prev = cols
    return sum(states.values())

def test(b, u):
    v = 2*b + 2 - u
    lam = tuple(max(0, min(b, v-i)-i+1) for i in range(1, b+1))
    mu = tuple(max(0, u-2*i) for i in range(1, b+1))
    cells = [(i, j) for i in range(1, b+1)
             for j in range(i+mu[i-1], i+lam[i-1])]
    assert cells == [(i, j) for i in range(1, b+1) for j in range(i, b+1)
                     if u <= i+j <= v]
    d, h = len(cells), v-u+1
    q, eps = divmod(d-h, 2)
    index = {c: r for r, c in enumerate(cells)}

    ideals = [0]
    for r, (i, j) in enumerate(cells):
        pred = [(i-1, j), (i, j-1)]
        need = sum(1 << index[p] for p in pred if p in index)
        assert bool(need) == (i+j > u)
        assert ((i+1, j) in index or (i, j+1) in index) == (i+j < v)
        bit = 1 << r
        ideals += [m | bit for m in ideals if m & need == need]

    where = {m: s for s, m in enumerate(ideals)}
    edges = []
    for r in range(d):
        bit = 1 << r
        edges.append([(s, t) for t, m in enumerate(ideals)
                      if m & bit and (s := where.get(m ^ bit)) is not None])

    # In one row-major sweep, each inclusion I <= J is counted once:
    # add precisely the cells of J\I in this fixed linear extension order.
    dp = [0] * len(ideals)
    dp[where[0]] = 1
    top = where[(1 << d)-1]
    F = {}
    for k in range(1, q+3):
        for batch in edges:
            for src, dst in batch:
                dp[dst] += dp[src]
        F[k] = dp[top]
    assert F[1] == 1 and F[2] == len(ideals)
    assert F[3] == direct_three_color_count(cells, b)

    ks = range(1, q+2)
    H = interpolate(
        [k*(k+h-1) for k in ks],
        [Fraction(F[k], prod(range(k, k+h)) * (2*k+h-1)**eps) for k in ks]
    )
    den = lcm(*(c.denominator for c in H))
    hn = [int(c*den) for c in H]
    p = [hn[-1]]
    for c in reversed(hn[:-1]):
        p = [c] + times_linear(p, h-1)
    if eps:
        p = times_linear(p, h-1, 2)
    for j in range(h):
        p = times_linear(p, j)
    assert len(p) == d+1 and p[0] == 0 and p[d] > 0
    assert all(evaluate(p, k) == den*y for k, y in F.items())  # includes held-out q+2

    linear = Fraction(p[1], den)
    A = [sum((-1)**s * comb(d+1, s) * F[j+1-s] for s in range(j+1))
         for j in range(q+1)]
    linear_check = sum(Fraction((-1)**j * A[min(j, d-h-j)], d*comb(d-1, j))
                       for j in range(d-h+1))
    assert linear == linear_check == factorial(h-1)*(h-1)**eps*H[0]
    neg = [i for i, c in enumerate(p) if c < 0]
    print(b, u, d, h, F[2], F[3], linear,
          sum(c > 0 for c in p), sum(c == 0 for c in p), len(neg),
          sum(c < 0 for c in hn), flush=True)
    if neg:
        j = neg[0]
        print("COUNTEREXAMPLE:", "lambda", tuple(filter(None, lam)),
              "mu", tuple(filter(None, mu)), "degree", j,
              "coefficient", Fraction(p[j], den), "F(1)..F(q+1)", [F[k] for k in ks],
              flush=True)
    return linear, d, len(neg)

print("b u d h F(2) F(3) [t]F positive_F zero_F negative_F negative_H")
results = {(b, u): test(b, u) for b in range(12, 16)
           for u in range(b//2+1, b//2+4)}
key = min(results, key=lambda k: results[k][0])
print("Minimum linear coefficient:", key, results[key][0])
print("Total positive-degree coefficients tested:", sum(d for _, d, _ in results.values()))
```
