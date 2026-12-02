```python
from functools import cache
from itertools import product
from math import comb
from sympy import Poly, symbols, oo

@cache
def rim_paths(K, m):
    # A[i,j] = 1 if i+j <= K. Return A^(m-1) using prefix sums.
    rows = [[int(i == j) for j in range(K + 1)] for i in range(K + 1)]
    for _ in range(m - 1):
        for i, row in enumerate(rows):
            prefix = []
            total = 0
            for x in row:
                total += x
                prefix.append(total)
            rows[i] = prefix[::-1]
    return rows

def endpoint(m, k, prev, rung, nxt):
    assert prev + rung + nxt == k
    # Lower minus upper rim labels alternate delta,-delta. Subtract the
    # forced lower bounds on upper labels; adjacent residuals sum to <= K.
    return sum(rim_paths(k - abs(delta), m)
               [nxt - max(0, -delta)][prev - max(0, delta)]
               for delta in range(-nxt, prev + 1))

def direct_endpoint(m, k):
    from collections import Counter
    counts = Counter()
    for a in product(range(k + 1), repeat=m):
        r = [k - a[i-1] - a[i] for i in range(m)]
        if min(r) < 0:
            continue
        for start in range(k + 1):
            b = start
            for ri in r:
                b = k - ri - b
                if b < 0:
                    break
            else:
                if b == start:
                    counts[a[-1], r[0], a[0]] += 1
    return counts

def gate(states, values, pinned, k):
    totals = [0] * (k + 1)
    for u, v in zip(states, values):
        totals[u[pinned]] += v
    return [totals[u[pinned]] for u in states]

Q = 8
orientations = ("rung-middle", "rung-first")
L = {(o, q): [] for o in orientations for q in range(1, Q + 1)}
for k in range(10 + 2*Q + 2):
    states = [(a, b, k-a-b) for a in range(k+1) for b in range(k-a+1)]
    left = [endpoint(4, k, *u) for u in states]
    right = {
        "rung-middle": [endpoint(6, k, *u) for u in states],
        "rung-first": [endpoint(6, k, c, a, b) for a, b, c in states],
    }
    if k <= 2:
        for m, values in ((4, left), (6, right["rung-middle"])):
            direct = direct_endpoint(m, k)
            assert values == [direct[u] for u in states]
    for q in range(1, Q+1):
        left = gate(states, left, 2, k)  # 12
        left = gate(states, left, 0, k)  # 23
        for o in orientations:
            L[o, q].append(sum(x*y for x, y in zip(left, right[o])))

t = symbols("t")
for o in orientations:
    print("Hexagonal prism endpoint:", o, flush=True)
    for q in range(1, Q+1):
        d = 10 + 2*q
        s = d - 2
        b = s//2
        counts = L[o, q]
        h = [sum((-1)**i * comb(d+1, i) * counts[j-i]
                 for i in range(min(d+1, j)+1)) for j in range(len(counts))]
        assert h[s] == 1 and not any(h[s+1:]) and h[:s+1] == h[:s+1][::-1]
        g = []
        for j in range(b+1):
            g.append(h[j] - sum(comb(s-2*i, j-i)*v for i, v in enumerate(g)))
        p = Poly.from_list(g[::-1], gens=t)
        print("q =", q, "L(0..%d) =" % b, counts[:b+1],
              "gamma =", g, "distinct negative gamma roots =", p.count_roots(-oo, 0),
              flush=True)
```
