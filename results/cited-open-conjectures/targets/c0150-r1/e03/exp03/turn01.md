```python
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod
import numpy as np

P = 998244353
POINTS = (3, 243)
COLS = [c for c in product("01", repeat=4) if c.count("1") == 2]
FLIP = str.maketrans("01", "10")

def complement(rows):
    return tuple(sorted(w.translate(FLIP) for w in rows))

def evaluator(q, n):
    inv = np.array([0] + [pow((1 - pow(q, j, P)) % P, -1, P)
                           for j in range(1, n + 1)], dtype=object)
    # Rows 0..3 track [y^k], where y marks omitted matching edges.
    # Row 4 independently evaluates at y=1, with no truncation.
    def mul(a, b):
        out = np.zeros((5, a.shape[1] + b.shape[1] - 1), dtype=object)
        for k in range(4):
            for i in range(k + 1):
                out[k] += np.convolve(a[i], b[k-i])
        out[4] = np.convolve(a[4], b[4])
        return out % P

    def times_z(a):
        return np.pad(a, ((0, 0), (1, 0)), constant_values=0)

    def integrate(b):
        # If z=q^c is the root-color weight, sum z^j over c>=0.
        assert not any(b[:, 0])
        return (b @ inv[:b.shape[1]]) % P

    def edge(b, matched):
        # For a fixed parent color, inclusion-exclusion gives
        # (y if matched else 1)*S_child - B_child(z).
        s = integrate(b)
        a = -b
        if matched:
            a[1:4, 0] += s[:3]
        else:
            a[:4, 0] += s[:4]
        a[4, 0] += s[4]
        return a % P

    leaf = np.zeros((5, 2), dtype=object)
    leaf[0, 1] = leaf[4, 1] = 1
    mate = edge(leaf, True)

    @cache
    def arm(w):
        # Bits run hub to tip: 1 = same endpoint, 0 = opposite.
        if not w:
            b = times_z(mate)
        elif w[0] == "1":
            b = times_z(mul(mate, arm(w[1:])))
        else:
            b = times_z(edge(times_z(arm(w[1:])), True))
        return edge(b, False)

    @cache
    def two(u, v):
        return mul(arm(u), arm(v))

    def evaluate(rows):
        arms = mul(two(*rows[:2]), two(*rows[2:]))
        return tuple(map(int, integrate(times_z(mul(mate, arms)))))
    return evaluate

states = {("", "", "", "")}
for d in range(1, 7):
    states = {tuple(sorted(w + b for w, b in zip(rows, col)))
              for rows in states for col in COLS}
    orbit_size = lambda rows: 24 // prod(factorial(k) for k in Counter(rows).values())
    assert sum(map(orbit_size, states)) == 6**d
    if d < 3:
        continue
    pairs = sorted((r, complement(r)) for r in states if r < complement(r))
    fixed = sum(r == complement(r) for r in states)
    assert 2*len(pairs) + fixed == len(states)
    n = 8*d + 10
    print("d, order, labeled, arm-orbits, self-complementary, unordered pairs:",
          d, n, 6**d, len(states), fixed, len(pairs), flush=True)
    full_survivors = set(pairs)
    triple_survivors = set(pairs)
    for q in POINTS:
        evaluate = evaluator(q, n)
        full_ties, triple_ties = set(), set()
        full_product = triple_product = 1
        for r, s in pairs:
            a, b = evaluate(r), evaluate(s)
            assert a[:3] == b[:3], (d, q, r, s, a, b)
            df, dt = (a[4] - b[4]) % P, (a[3] - b[3]) % P
            if not df:
                full_ties.add((r, s))
            if not dt:
                triple_ties.add((r, s))
            full_product = full_product * df**2 % P
            triple_product = triple_product * dt**2 % P
            if d == 3:
                print("seed q, rows, (omit0,omit1,omit2,omit3,full):",
                      q, r, a, s, b)
        print("q, full ties, omit3 ties, full squared-difference product, omit3 product:",
              q, len(full_ties), len(triple_ties), full_product, triple_product,
              flush=True)
        full_survivors &= full_ties
        triple_survivors &= triple_ties
    print("both-point full survivors:", sorted(full_survivors))
    print("both-point omit3 survivors:", len(triple_survivors), flush=True)
```
