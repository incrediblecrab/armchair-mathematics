```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, permutations
from math import comb, factorial, prod

def test(q):
    S = (0, *accumulate(q))
    def inflate(p):
        return tuple(S[i + h] - r + 1 for i, h in enumerate(p)
                     for r in range(S[i] + 1, S[i + 1] + 1))

    lam, mu = inflate((7, 6, 4, 3, 2)), inflate((4, 2))
    start = mu + (0,) * (len(lam) - len(mu))
    sizes = [b - a for a, b in zip(start, lam)]
    D = sum(sizes)
    assert lam[0] == 13 and min(sizes) >= 0
    assert all(a > b for p in (lam, mu) for a, b in zip(p, p[1:]))

    # Pack the descent polynomial into an integer. Every prefix at a fixed
    # ideal extends injectively to a full row word by appending the remaining
    # cells in row-major order. Thus the multinomial bound prevents carries.
    bound = factorial(D) // prod(factorial(s) for s in sizes)
    bits = bound.bit_length()
    mask = (1 << bits) - 1
    layer = {start: {0: 1}}
    ideals = 1
    for _ in range(D):
        nxt = {}
        for a, last in layer.items():
            total, low = sum(last.values()), 0
            for i, limit in enumerate(lam):
                low += last.get(i, 0)
                if a[i] == limit or (i and a[i] + 1 >= a[i - 1]):
                    continue
                b = a[:i] + (a[i] + 1,) + a[i + 1:]
                # A row-major descent occurs precisely when the old row is > i.
                # Removing this last cell recovers a, so no other a writes (b,i).
                nxt.setdefault(b, {})[i] = low + ((total - low) << bits)
        layer = nxt
        ideals += len(layer)
    assert set(layer) == {lam} and ideals <= 2**13
    packed = sum(layer[lam].values())
    A = [(packed >> (j * bits)) & mask for j in range(D)]
    assert packed >> (D * bits) == 0 and A[0] == 1 and sum(A) <= bound
    while A[-1] == 0:
        A.pop()

    even = sum(Fraction(A[j], comb(D - 1, j)) for j in range(0, len(A), 2))
    odd = sum(Fraction(A[j], comb(D - 1, j)) for j in range(1, len(A), 2))
    linear = (even - odd) / D
    def F(t):
        return sum(a * comb(t + D - 1 - j, D) for j, a in enumerate(A))
    assert F(2) == ideals

    # Independent three-value count: choose two nested threshold ideals row by row.
    @cache
    def pairs(i, prev_a, prev_b):
        if i == len(lam):
            return 1
        hi_a = min(lam[i], max(0, prev_a - 1))
        hi_b = min(lam[i], max(0, prev_b - 1))
        return sum(pairs(i + 1, a, b)
                   for a in range(start[i], hi_a + 1)
                   for b in range(a, hi_b + 1))
    f3 = pairs(0, 14, 14)
    pairs.cache_clear()
    assert F(3) == f3

    # Convert the Newton expansion to integer monomial coefficients of D! F.
    v = [F(t) for t in range(D + 1)]
    differences = []
    while v:
        differences.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    fac = factorial(D)
    poly = [differences[D]]
    for k in reversed(range(D)):
        poly = ([differences[k] * (fac // factorial(k)) - k * poly[0]]
                + [a - k * b for a, b in zip(poly, poly[1:])] + [poly[-1]])
    assert poly[0] == 0 and Fraction(poly[1], fac) == linear and poly[-1] == sum(A)
    return dict(q=q, lam=lam, mu=mu, D=D, A=A, linear=linear, even=even,
                odd=odd, F2=ideals, F3=f3, poly=poly)

qs = sorted(q for q in set(permutations((4, 3, 2, 1, 1, 1, 1)))
            if sum(x > 1 for x in q[2:5]) == 2)
assert len(qs) == 72
rows = [test(q) for q in qs]
sign = lambda x: (x > 0) - (x < 0)
print("assignments, distinct endpoint pairs:", len(rows), len({(r['lam'], r['mu']) for r in rows}))
print("D range:", min(r['D'] for r in rows), max(r['D'] for r in rows))
print("linear signs:", sorted(Counter(sign(r['linear']) for r in rows).items()))
print("all positive-degree coefficient signs:",
      sorted(Counter(sign(x) for r in rows for x in r['poly'][1:]).items()))
for i in (0, 1, 5, 6):
    group = [r for r in rows if r['q'][i] > 1]
    print("outside enlarged index, cases, min and max linear:", i + 1, len(group),
          str(min(r['linear'] for r in group)), str(max(r['linear'] for r in group)))
m = min(r['linear'] for r in rows)
print("minimizing assignments:", [r['q'] for r in rows if r['linear'] == m])
r = next(r for r in rows if r['linear'] == m)
for k in ('q', 'lam', 'mu', 'D', 'F2', 'F3', 'A', 'even', 'odd', 'linear'):
    print(k, r[k])
hit = next(((r, k) for r in rows for k, x in enumerate(r['poly']) if x < 0), None)
if hit:
    r, k = hit
    print("COUNTEREXAMPLE:", r['q'], r['lam'], r['mu'], "degree", k,
          "coefficient", Fraction(r['poly'][k], factorial(r['D'])), "A", r['A'])
```
