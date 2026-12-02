```python
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial

def shape(u, rows):
    v = u + 8
    outer = {(i, j) for b in rows for i in range(1, b + 1)
             for j in range(i, v - b + 1)}
    inner = {(i, j) for i, j in outer if j < u - 1 and i < u // 2}
    def parts(cells):
        return tuple(sum(r == i for r, j in cells) for i in range(1, v // 2 + 1))
    return parts(outer), parts(inner), sorted(outer - inner)

def count_ideals(lam, mu):
    @cache
    def rec(i, prev):
        if i == len(lam):
            return 1
        return sum(rec(i + 1, x) for x in
                   range(mu[i], min(lam[i], max(0, prev - 1)) + 1))
    return rec(0, lam[0] + 1)

def descents(pred, h, expected):
    m = len(pred)
    masks = [0]
    for k, need in enumerate(pred):
        masks.extend([s | (1 << k) for s in masks if s & need == need])
    assert len(masks) == expected and masks[-1] == (1 << m) - 1
    index = {s: i for i, s in enumerate(masks)}
    edges = []
    for k, need in enumerate(pred):
        bit = 1 << k
        edges.append([(i, index[s | bit]) for i, s in enumerate(masks)
                      if not (s & bit) and s & need == need])

    # The first zeta sweep from the empty ideal gives one at every ideal.
    ways = [1] * expected
    degree = m - h
    mid = degree // 2
    half, values = [], []
    for k in range(mid + 3):
        if k:
            for layer in edges:
                for i, j in layer:
                    ways[j] += ways[i]
        values.append(ways[-1])  # Omega(k+1): entries 0,...,k
        if k <= mid:
            half.append(ways[-1] - sum(a * comb(m + k - d, m)
                                       for d, a in enumerate(half)))
    A = [half[min(d, degree - d)] for d in range(degree + 1)]
    assert min(A) >= 0 and A[0] == 1 and A[1] == expected - m - 1
    for k in (mid + 1, mid + 2):
        assert values[k] == sum(a * comb(m + k - d, m)
                                for d, a in enumerate(A) if d <= k)
    return A

def parity(A, m):
    terms = [F(a, comb(m - 1, d)) for d, a in enumerate(A)]
    return sum(terms[::2]), sum(terms[1::2])

def monomials(A, m):
    # Integer coefficients of m! Omega(t), in ascending order.
    result = [0] * (m + 1)
    for d, a in enumerate(A):
        p = [a]
        for c in range(-d, m - d):
            p = [c*x + y for x, y in zip(p + [0], [0] + p)]
        result = [x + y for x, y in zip(result, p)]
    return result

star = descents([0, 1, 1, 1, 1], 2, 17)
e, o = parity(star, 5)
assert star == [1, 11, 11, 1] and (e - o) / 5 == F(-1, 30)

screen = []
for u in (10, 12, 14, 16):
    v = u + 8
    n_common = n_eligible = n_extra = n_extra_eligible = 0
    for q in (2, 3):
        for extra in combinations(range(2, v // 2), q):
            rows = (1, *extra, v // 2)
            def common(i):
                return i >= u // 2 and v - i >= u - 1
            if not any(map(common, rows)):
                continue
            extra_common = any(map(common, extra))
            lam, mu, cells = shape(u, rows)
            m = len(cells)
            n = count_ideals(lam, mu)
            n_common += 1
            n_extra += extra_common
            if n <= 30000:
                n_eligible += 1
                n_extra_eligible += extra_common
                screen.append((F(n - m - 1, m - 1), u, rows, m, n, extra_common))
    print("screen u, common/eligible, common-among-extras/eligible:",
          u, (n_common, n_eligible), (n_extra, n_extra_eligible))

screen.sort(key=lambda x: (-x[0], x[1], x[2]))
top = [s for s in screen if s[-1]][:8]
print("Same eight if endpoints may witness commonality:", top == screen[:8])
print("Eighth-place score, number tied at cutoff:",
      top[-1][0], sum(s[-1] and s[0] == top[-1][0] for s in screen))

results = []
for score, u, rows, m, n, _ in top:
    lam, mu, cells = shape(u, rows)
    index = {p: k for k, p in enumerate(cells)}
    pred = [sum(1 << index[p] for p in ((i-1, j), (i, j-1)) if p in index)
            for i, j in cells]
    assert {p for p, need in zip(cells, pred) if not need} == {(1, u-1), (u//2, u//2)}
    assert {(i,j) for i,j in cells if (i+1,j) not in index and (i,j+1) not in index
            } == {(r,u+8-r) for r in rows}
    A = descents(pred, 9, n)
    E, O = parity(A, m)
    L = (E - O) / m
    p = monomials(A, m)
    assert p[0] == 0 and F(p[1], factorial(m)) == L and sum(p) == factorial(m)
    bad = [j for j in range(1, m+1) if p[j] <= 0]
    print("u, B rows, cells, ideals, score, linear coeff, 1-O/E (approx), nonpositive degrees:",
          u, rows, m, n, str(score), str(L), f"{float(1-O/E):.5e}", bad)
    if bad:
        print("A =", A, "coefficients =", [(j, str(F(p[j], factorial(m)))) for j in bad])
    results.append((O/E, u, rows, lam, tuple(x for x in mu if x), E, O, L, A))

ratio, u, rows, lam, mu, E, O, L, A = max(results, key=lambda x: x[0])
print("Largest O/E: u, B rows, lambda, mu =", u, rows, lam, mu)
print("E =", E, "\nO =", O, "\nO/E =", ratio, "\n1-O/E =", 1-ratio, "\n[t]Omega =", L)
print("First half of descent vector, inclusive =", A[:(len(A)+1)//2])
```
