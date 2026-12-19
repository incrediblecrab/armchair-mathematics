```python
from collections import Counter
from math import comb, factorial
import sympy as sp

# T[n] counts n-vertex plane trees by (ee, oe), with root at level 0.
# F[n][p] counts ordered child forests by the same statistics relative
# to their parent, with p the parity of the number of children.
limit = 36
T = [Counter()]
F = [(Counter({(0, 0): 1}), Counter())]
checked = 0
t = sp.symbols("t")

for n in range(1, limit + 2):
    trees = Counter()
    for parity, forest in enumerate(F[n - 1]):
        for (a, b), count in forest.items():
            trees[a + (parity == 0), b] += count
    T.append(trees)

    N = n - 1
    if N:
        m, e = divmod(N, 2)
        actual = Counter()
        for (a, b), count in trees.items():
            assert a % 2 == 1 - e and b % 2 == e
            actual[a // 2, b // 2] += count
        assert sum(actual.values()) == comb(2 * N, N) // (N + 1)

        h = []
        for j in range(m + 1):
            q, r = divmod(N * factorial(m + j + e - 1),
                          factorial(m - j) * factorial(2 * j + e))
            assert r == 0
            h.append(q)
        predicted = Counter()
        rows = {}
        for i in range(m + 1):
            d = m - i
            scale = comb(m + i, 2 * i + 1 - e)
            if not scale:
                continue
            row = []
            for j in range(d + 1):
                q, r = divmod(scale * h[j] * h[d - j], N)
                assert r == 0 and q > 0
                predicted[i, j] = q
                row.append(q)
            rows[i] = row
        assert actual == predicted, (N, actual - predicted, predicted - actual)
        checked += len(rows)

        if N == 6:
            print("N=6, exact rows (constant coefficient first):", rows)
        if N in (6, 12, 13, 36):
            negative_roots = []
            for row in rows.values():
                p = sp.Poly.from_list(row[::-1], t, domain=sp.ZZ)
                count = sum(mult for _, mult in p.intervals(sup=0))
                assert p.TC() > 0 and count == p.degree()
                negative_roots.append(count)
            print("N =", N, "negative root counts by nonzero slice:", negative_roots)

    if N < limit:
        forest = (Counter(), Counter())
        for k in range(1, n + 1):
            for parity, rest in enumerate(F[n - k]):
                out = forest[1 - parity]
                for (a, b), c in rest.items():
                    for (u, v), s in T[k].items():
                        out[a + v, b + u] += c * s
        F.append(forest)

print("Exact agreement with tree definitions: N=1..36,", checked, "nonzero slices.")

# Independently generate C_N(x) = 2*T_N(x/2) using its integer recurrence.
x = sp.Poly(t, t, domain=sp.ZZ)
prev, cur = sp.Poly(2, t, domain=sp.ZZ), x
for N in range(1, 161):
    m, e = divmod(N, 2)
    for j in range(m + 1):
        den = factorial(m - j) * factorial(2 * j + e)
        assert cur.nth(2 * j + e) * den == (
            (-1)**(m + j) * N * factorial(m + j + e - 1))
    assert all(power[0] % 2 == e for power in cur.monoms())
    prev, cur = cur, x * cur - prev
print("Exact Chebyshev coefficient identity: N=1..160.")
```
