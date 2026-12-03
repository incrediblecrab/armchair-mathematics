```python
from fractions import Fraction as R
from itertools import combinations, product
from math import comb, factorial

def outer(g):
    gaps = dict(zip((2, 4, 6), g))
    rows = [1]
    for i in range(7, 0, -1):
        rows.append(rows[-1] + gaps.get(i, 1))
    return tuple(reversed(rows))

shapes = {g: outer(g) for g in product((2, 3), repeat=3)}
cap = shapes[3, 3, 3]

def interval(lo, prefix=()):
    r = len(prefix)
    if r == len(cap):
        yield prefix
        return
    hi = min(cap[r], max(0, prefix[-1] - 1)) if r else cap[r]
    for x in range(lo[r], hi + 1):
        yield from interval(lo, prefix + (x,))

def differences(v):
    c = []
    while v:
        c.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    return c

def monomials(c):
    d = len(c) - 1
    den = factorial(d)
    nums = [0] * (d + 1)
    falling = [1]
    for k, ck in enumerate(c):
        w = ck * (den // factorial(k))
        for j, a in enumerate(falling):
            nums[j] += w * a
        falling = [a - k*b for a, b in zip([0] + falling, falling + [0])]
    return [R(a, den) for a in nums]

B = [R(1)]
for n in range(1, sum(cap) + 1):
    B.append(1 - sum(comb(n+1, j)*b for j, b in enumerate(B)) / (n+1))
assert B[1:5] == [R(1, 2), R(1, 6), 0, -R(1, 30)]

results = {}
signs = {name: [0, 0, 0] for name in ("P", "Q")}  # positive, zero, negative
for h in (3, 4, 5):
    mu = tuple(range(h, 0, -1)) + (0,) * (8-h)
    nu = (h+1,) + mu[1:]
    states = list(interval(mu))
    idx = {a: i for i, a in enumerate(states)}
    ends = {g: idx[a] for g, a in shapes.items()}
    row_edges = [[] for _ in cap]
    ie = []
    for i, a in enumerate(states):
        corners = []
        for r in range(8):
            b = list(a)
            b[r] -= 1
            j = idx.get(tuple(b))
            if j is not None:
                assert j < i
                row_edges[r].append((i, j))
                corners.append(r)
        plus, minus = [], []
        for k in range(1, len(corners)+1):
            for cut in combinations(corners, k):
                b = list(a)
                for r in cut:
                    b[r] -= 1
                (plus if k % 2 else minus).append(idx[tuple(b)])
        ie.append((plus, minus))

    q = [0] * len(states)
    p = q.copy()
    q[idx[nu]] = p[idx[mu]] = 1
    qvalues = {g: [0] for g in shapes}
    pchains = {g: [0] for g in shapes}
    D = sum(cap) - sum(mu)
    for k in range(1, D+2):
        # Weak threshold chains for Q: enlarge each row, top to bottom.
        for edges in row_edges:
            for i, j in edges:
                q[i] += q[j]

        # Independent strict-chain DP for P. Proper subideals are the union
        # of the intervals obtained by removing one available corner.
        z = p.copy()
        for i, (plus, minus) in enumerate(ie):
            z[i] += sum(z[j] for j in plus) - sum(z[j] for j in minus)
        p = [a-b for a, b in zip(z, p)]
        for g, i in ends.items():
            qvalues[g].append(q[i])
            pchains[g].append(p[i])

    for g, lam in shapes.items():
        d = sum(lam) - sum(mu)
        cq = differences(qvalues[g])
        cp = pchains[g]
        assert not any(cq[d:]) and not any(cp[d+1:])
        assert all(cp[k] == cq[k] + cq[k-1] for k in range(1, D+2))
        Q = monomials(cq[:d])
        P = monomials(cp[:d+1])
        bern = sum(a*b for a, b in zip(Q, B))
        signed = sum(R((-1)**(k-1)*cp[k], k) for k in range(1, d+1))
        assert bern == signed == P[1]
        assert P[0] == Q[0] == 0
        for name, poly, inner in (("P", P, mu), ("Q", Q, nu)):
            for j, a in enumerate(poly[1:], 1):
                signs[name][0 if a > 0 else 1 if a == 0 else 2] += 1
                if a < 0:
                    print("NEGATIVE", name, "lambda", lam, "inner", inner,
                          "degree", j, "coefficient", str(a))
        results[g, h] = (bern, Q[1], qvalues[g][2], qvalues[g][3], -Q[4]/30)

print("Positive-degree sign totals (+,0,-):", signs)
print("gaps | original linear coefficient for h=3,4,5")
for g in shapes:
    print(g, *(str(results[g, h][0]) for h in (3, 4, 5)), sep=" | ")
for i, name in enumerate(("original", "minimum removed")):
    g, h = min(results, key=lambda x: results[x][i])
    print("Least linear coefficient:", name, str(results[g,h][i]),
          "gaps", g, "h", h, "lambda", shapes[g])
g, h = min(results, key=lambda x: results[x][0])
a, q1, q2val, q3val, quartic = results[g, h]
print("At original minimum: Q linear =", str(q1), "Q(2), Q(3) =", q2val, q3val,
      "quartic Bernoulli contribution =", str(quartic))
```
