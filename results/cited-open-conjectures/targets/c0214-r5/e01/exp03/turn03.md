```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

# Extend the seed to lambda=(2m-1,2m-3,...,1), mu=(2m-4,2m-6,...,2).
# After fixing the middle entries of two successive three-cell rows,
# the shared constraints give H[b,c]=(1+min(b,c))*(t-max(b,c)).
def apply_H(v):
    t = len(v)
    left = 0
    right = sum((t-b)*v[b] for b in range(t))
    w = []
    for b, a in enumerate(v):
        left += (b+1)*a
        right -= (t-b)*a
        w.append((t-b)*left + (b+1)*right)
    return w

# Independent direct count using only row coordinates and column inequalities.
def from_cells(m, t):
    lam = tuple(range(2*m-1, 0, -2))
    mu = tuple(range(2*m-4, 0, -2))
    prev = {(): 1}
    prev_lo = prev_hi = 0
    for i, width in enumerate(lam):
        lo = i + (mu[i] if i < len(mu) else 0)
        hi = i + width
        overlap = range(max(lo, prev_lo), min(hi, prev_hi))
        prev = {
            row: sum(a for old, a in prev.items()
                     if all(old[c-prev_lo] <= row[c-lo] for c in overlap))
            for row in combinations_with_replacement(range(t), hi-lo)
        }
        prev_lo, prev_hi = lo, hi
    return sum(prev.values())

M = 64
deg = [0] + [3*m-2 for m in range(1, M+1)]
values = [[] for _ in deg]
for t in range(deg[-1]+1):
    v = [1]*t
    for m in range(1, M+1):
        f = sum(v)  # 1^T H^(m-1) 1
        if t <= deg[m]:
            values[m].append(f)
        if t <= 5 and m <= 8:
            assert f == from_cells(m, t), (m, t, f)
        if m < M:
            v = apply_H(v)

facts = [factorial(i) for i in range(deg[-1]+1)]
least = None
positive_terms = 0
for m in range(1, M+1):
    N = deg[m]
    diffs = values[m]
    chains = []
    while diffs:
        chains.append(diffs[0])
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    assert len(chains) == N+1 and chains[0] == 0 and chains[N] > 0
    # Convert sum c_j binom(t,j) to the monomial coefficients of N! F(t).
    p = [chains[N]]
    for j in range(N-1, -1, -1):
        p = [-j*p[0] + (facts[N]//facts[j])*chains[j]] + [
            a-j*b for a, b in zip(p, p[1:])
        ] + [p[-1]]
    assert p[0] == 0
    for k in range(1, N+1):
        if p[k] < 0:
            print("NEGATIVE: m, degree, coefficient, strict-chain counts:",
                  m, k, Fraction(p[k], facts[N]), chains[1:], flush=True)
            raise SystemExit
        positive_terms += int(p[k] > 0)
    linear = Fraction(p[1], facts[N])
    assert linear == Fraction(2, m*comb(2*m, m)), (m, linear)
    if m == 5:
        print("seed strict-chain counts:", chains[1:])
    if m in (5, 10, 20, 40, 64):
        print("m, cells, linear coefficient:", m, N, linear)
print("positive nonconstant coefficients:", positive_terms, "out of", sum(deg))
print("linear coefficient equals 2/(m*binom(2m,m)) for every m=1..64")
```
