```python
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, lcm
import numpy as np

P = 30
D = 3 * P - 4
scale = lcm(*range(1, D + 1))

@cache
def weight(p, y, j):
    a, c = p - j, y + j
    return F((a - c) * factorial(a - 1) * factorial(c - 1), factorial(a + c))

@cache
def base(p):
    return F(2, p * (p - 1) * (p - 2))

def W(a):
    return F(factorial(a - 1) * factorial(a), factorial(2 * a + 1))

best, args = {}, {}
tested = nonpositive = mismatches = 0
first_mismatch = None

for b in range(1, P):
    # A sublevel set of a filling, together with the deleted (b), has
    # these three row lengths. Trailing zero rows are allowed.
    states = [(u, v, w) for u in range(b, P + 1)
              for v in range(u) for w in range(max(1, v))]
    u, v, w = np.array(states, dtype=int).T
    ix = (u - b, v, w)
    grid = np.zeros((P - b + 1, P, P - 1), dtype=object)
    chains = np.zeros(len(states), dtype=object)
    chains[states.index((b, 0, 0))] = 1
    linear = np.zeros_like(chains)
    if b == 1:
        sample = states.index((4, 3, 2))
        certificate = []

    for k in range(1, 3 * P - 3 - b + 1):
        grid[ix] = chains
        # Sum over coordinatewise smaller states, excluding equality.
        prefix = grid.cumsum(0).cumsum(1).cumsum(2)
        chains = prefix[ix] - chains
        linear += ((1 if k % 2 else -1) * (scale // k)) * chains
        if b == 1 and k <= 8:
            certificate.append(int(chains[sample]))

    for (p, q, h), n in zip(states, linear):
        if not (h >= 1 and b <= q):
            continue
        L = F(int(n), scale)
        tested += 1
        nonpositive += int(L <= 0)
        formula = base(p) + max(h - b + 1, 0) * weight(p, q, 1) + weight(p, h, 2)
        if L != formula:
            mismatches += 1
            if first_mismatch is None:
                first_mismatch = ((p, q, h, b), L, formula)
        if p not in best or L < best[p]:
            best[p], args[p] = L, [(q, h, b)]
        elif L == best[p]:
            args[p].append((q, h, b))

print("Direct strict-chain scan: shapes, nonpositive linear terms, minor-formula mismatches:",
      tested, nonpositive, mismatches)
if first_mismatch:
    print("First mismatch (p,q,h,b), direct, formula:", first_mismatch)
print("(4,3,2)/(1): strict chain counts c_1,...,c_8 =", certificate)
print("Its [t] is sum((-1)^(k-1)c_k/k) =",
      sum(F((-1)**(k-1) * c, k) for k, c in enumerate(certificate, 1)))

failures, ties = [], []
for p in range(3, P + 1):
    A = base(p)
    N = (p - 2) * W(p - 1) + W(p - 2)
    assert N / A == F(p*p + 2, comb(2*p, p))
    if best[p] != A - N or (p - 1, p - 2, 1) not in args[p]:
        failures.append((p, best[p], A - N, args[p][:3]))
    if len(args[p]) != 1:
        ties.append((p, len(args[p])))
    if p in (3, 4, 5, 10, 20, 30):
        print(f"p={p}: min={best[p]}, (A-min)/A={(A-best[p])/A}, argmin={args[p][:3]}")
print("Extremum failures:", failures)
print("Widths with tied minima:", ties)
```
