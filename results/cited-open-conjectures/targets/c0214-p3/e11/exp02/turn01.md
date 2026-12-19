```python
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

def proper_chains(values, degree):
    v = values[:degree + 2]
    out = []
    for _ in range(degree + 1):
        out.append(v[0])
        v = [y - x for x, y in zip(v, v[1:])]
    assert v == [0] and out[-1] > 0
    return out

def monomials(chains):
    n = len(chains) - 1
    den = factorial(n)
    out = [0] * (n + 1)
    falling = [1]
    for j, count in enumerate(chains):
        scale = count * (den // factorial(j))
        for i, x in enumerate(falling):
            out[i] += scale * x
        falling = [x - j*y for x, y in zip([0] + falling, falling + [0])]
    return [F(x, den) for x in out]

B = [F(1)]
for j in range(1, 70):
    B.append(-sum(comb(j + 1, i) * B[i] for i in range(j)) / (j + 1))
B[1] = -B[1]  # B_j(1) rather than B_j(0)
assert B[1] == F(1, 2) and B[4] == -F(1, 30)
star = proper_chains([k**4 for k in range(6)], 4)
assert star == [0, 1, 14, 36, 24] and monomials(star) == [0, 0, 0, 0, 1]

def sweep(c, a, b):
    mu = (c-2, c-3, c-a-3, c-a-4, c-b-5, c-b-6, 0, 0, 0)
    states = []
    def visit(prefix, cap):
        i = len(prefix)
        if i == 9:
            states.append(prefix)
            return
        for x in range(mu[i], cap + 1):
            visit(prefix + (x,), max(0, x-1))
    visit((), c)
    idx = {s: i for i, s in enumerate(states)}

    # For I <= J there is exactly one path that grows each row from
    # I_i to J_i, top row first. These prefix sums apply the ideal zeta map.
    edges = [[] for _ in range(9)]
    for dest, s in enumerate(states):
        for i, x in enumerate(s):
            if x > mu[i] and (i == 8 or s[i+1] == 0 or x-1 > s[i+1]):
                prev = s[:i] + (x-1,) + s[i+1:]
                src = idx[prev]
                assert src < dest
                edges[i].append((src, dest))
    targets = {}
    for r in (8, 9):
        lam = tuple(range(c, c-r, -1)) + (0,)*(9-r)
        q = list(lam)
        q[r-1] -= 1
        cells = {(i+1, j) for i in range(r)
                 for j in range(i+1+mu[i], i+1+lam[i])}
        minima = sorted((i, j) for i, j in cells
                        if (i-1, j) not in cells and (i, j-1) not in cells)
        maxima = [(i, j) for i, j in cells
                  if (i+1, j) not in cells and (i, j+1) not in cells]
        assert [i for i, j in minima] == [1, 3, 5, 7] and maxima == [(r, c)]
        targets[r] = (len(cells), idx[lam], idx[tuple(q)], [0], [0])
    dp = [0]*len(states)
    dp[idx[mu]] = 1
    for t in range(1, max(v[0] for v in targets.values()) + 2):
        for row in edges:
            for src, dest in row:
                dp[dest] += dp[src]
        for d, ip, iq, pv, qv in targets.values():
            pv.append(dp[ip])
            qv.append(dp[iq])
            assert pv[-1] - pv[-2] == qv[-1]
    return targets

rows = {}
for c, a, b in product((15, 16, 17), (3, 4), (6, 7)):
    for r, (d, ip, iq, pv, qv) in sweep(c, a, b).items():
        key = (c, r, a, b)
        C = proper_chains(pv, d)
        h = proper_chains(qv, d-1)
        omega, g = monomials(C), monomials(h)
        terms = [v * B[j] for j, v in enumerate(g)]
        pos = sum(x for x in terms if x > 0)
        neg = -sum(x for x in terms if x < 0)
        slope = sum(F((-1)**(j-1)*h[j], j*(j+1)) for j in range(1, d))
        assert pos - neg == slope == omega[1]
        bad = [(j, x) for j, x in enumerate(omega) if x < 0]
        if bad:
            print("COUNTEREXAMPLE", key, "negative coefficients", bad,
                  "intact C_0,...,C_d", C, flush=True)
        rows[key] = (slope, pos, neg, d, sum(x > 0 for x in omega), pv[:4])

print("(c,r,a,b) cells exact_slope relative_margin=(positive-abs_negative)/positive")
for key, (s, p, n, d, count, pv) in sorted(rows.items()):
    print(key, d, s, format(float(s/p), ".8e"))
print("positive nonconstant coefficients", sum(v[4] for v in rows.values()),
      "out of", sum(v[3] for v in rows.values()))
for label, criterion in (("minimum slope", lambda k: rows[k][0]),
                         ("closest cancellation", lambda k: rows[k][0]/rows[k][1])):
    key = min(rows, key=criterion)
    s, p, n, d, count, pv = rows[key]
    print(label, key, "slope", s, "positive", p, "abs_negative", n,
          "Omega(0..3)", pv)
```
