```python
from fractions import Fraction
from itertools import product
from math import comb

n, q = 8278, 2069
K = list(range(2656, 2819))  # Turn 8: all other normalized layers are zero.
B = [comb(n, k) for k in K]
choices = list(product((0, 1), repeat=2))

def quarter_vector(k):
    return (int(k < q) - int(3*q <= k < 4*q),
            int(q <= k < 2*q) - int(2*q <= k < 3*q))

# Exact remaining capacity for each of A0-A3 and A1-A2.
cap = [(0, 0)]
increments = []
for k in K:
    a, b = quarter_vector(k), quarter_vector(n-k)
    ds = [(l*a[0]+r*b[0], l*a[1]+r*b[1]) for l, r in choices]
    assert set(ds) == {(-u, -v) for u, v in ds}
    increments.append(ds)
    cap.append(tuple(cap[-1][j] + max(d[j] for d in ds) for j in range(2)))

# For the largest occupied lower index t, use the degree-two test
# (-1)^t [(n-2(t-2))^2 - (n-2k)^2]. Its folded coefficients multiply
# S_k=F(k)+F(n-k), so the remaining contribution has exact interval bounds.
tests, worst = [], (Fraction(0), None)
for h, t in enumerate(K):
    coeff = [(-1 if (t-k) % 2 else 1) * b *
             ((n-2*(t-2))**2 - (n-2*k)**2) for k, b in zip(K[:h+1], B)]
    lo, hi = [0], [0]
    for c in coeff:
        lo.append(lo[-1] + 2*min(c, 0))
        hi.append(hi[-1] + 2*max(c, 0))
    assert coeff[h] > 0
    ratio = Fraction(-lo[h], coeff[h])
    if worst[1] is None or ratio > worst[0]:
        worst = ratio, t
    tests.append((coeff, lo, hi))

stats = dict(balance_prunes=0, moment_prunes=0, constant_leaves=0, nonconstant_leaves=0)
candidates = []

def visit(i, pivot, value, d0, d1, support):
    if abs(d0) > cap[i+1][0] or abs(d1) > cap[i+1][1]:
        stats["balance_prunes"] += 1
        return
    if pivot is not None:
        _, lo, hi = tests[pivot]
        if not (value + lo[i+1] <= 0 <= value + hi[i+1]):
            stats["moment_prunes"] += 1
            return
    if i < 0:
        assert (d0, d1) == (0, 0)
        if not support:
            stats["constant_leaves"] += 1
            return
        stats["nonconstant_leaves"] += 1
        terms = [(k, (-1 if k % 2 else 1)*comb(n, k)) for k in support]
        def moment(j):
            return sum(w*k**j for k, w in terms)
        ms = tuple(moment(j) for j in range(4))
        if ms == (0, 0, 0, 0):
            j, mj = next((j, v) for j in range(4, n+1) if (v := moment(j)))
            candidates.append((sorted(support), ms, j, mj))
        return
    k = K[i]
    for (l, r), (u, v) in zip(choices, increments[i]):
        h = i if pivot is None and (l or r) else pivot
        add = tests[h][0][i]*(l+r) if h is not None else 0
        visit(i-1, h, value+add, d0+u, d1+v,
              support + ((k,) if l else ()) + ((n-k,) if r else ()))

visit(len(K)-1, None, 0, 0, 0, ())
print("pairs:", len(K), "largest cancellation ratio attained at t =", worst[1],
      "exact ceiling of 1000 times that ratio:", -(-1000*worst[0].numerator // worst[0].denominator))
print(stats)
print("counterexamples (support, M0..M3, first nonzero order, moment):", candidates)
assert stats["constant_leaves"] == 1
if not candidates:
    print("EXCLUDED: Delta(8278) <= 3.")
```
