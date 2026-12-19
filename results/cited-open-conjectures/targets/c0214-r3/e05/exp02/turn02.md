```python
from fractions import Fraction
from math import factorial, lcm
import numpy as np

def predicted_linear(lo, hi):
    rows = [(i, i+a, i+b-1)
            for i, (a, b) in enumerate(zip(lo, hi), 1) if b > a]
    if not rows:
        return "empty", Fraction(0)
    if any(j != i+1 or max(left, left2) > min(right, right2)
           for (i, left, right), (j, left2, right2) in zip(rows, rows[1:])):
        return "disconnected", Fraction(0)

    n = len(rows)
    if lo[5] == 0 and hi[6] == 1:  # Both (6,6) and (7,7) occur.
        q = rows[0][2] - 6
        return "cap", Fraction(2*factorial(q)*factorial(n-1), factorial(q+n))

    assert all(l >= ll and r >= rr
               for (_, l, r), (_, ll, rr) in zip(rows, rows[1:]))
    q = rows[0][2] - rows[-1][1] + 1
    return "ordinary", Fraction(factorial(q-1)*factorial(n-1), factorial(q+n-1))

def verify(w, lo):
    top = (w+14, w+11, w+8, w+5, w+2, 2, 1)
    dims = tuple(b-a+1 for a, b in zip(lo, top))
    offsets = np.indices(dims, sparse=True)
    parts = [a+x for a, x in zip(lo, offsets)]
    valid = np.ones(dims, dtype=bool)
    for a, b in zip(parts, parts[1:]):
        valid &= (a > b) | (b == 0)

    # Compute the row of log(Z) directly by counting strict chains.
    d = sum(top)-sum(lo)
    scale = lcm(*range(1, d+1))
    chains = np.zeros(dims, dtype=object)
    chains[(0,)*7] = 1
    linear = np.zeros(dims, dtype=object)
    for k in range(1, d+1):
        nxt = chains
        for axis in range(7):
            nxt = nxt.cumsum(axis=axis)
        nxt[~valid] = 0
        chains = nxt-chains
        linear += ((-1)**(k-1)*(scale//k))*chains

    counts = dict.fromkeys(("cap", "ordinary", "disconnected"), 0)
    for idx in np.ndindex(dims):
        if not valid[idx] or not any(idx):
            continue
        hi = tuple(a+x for a, x in zip(lo, idx))
        kind, expected = predicted_linear(lo, hi)
        assert linear[idx]*expected.denominator == scale*expected.numerator, (lo, hi)
        counts[kind] += 1
    print("w", w, "lower", lo, "exact matches", counts)

for w in (5, 4):
    for lo in ((14,11,8,5,2,0,0), (16,13,9,6,2,0,0),
               (15,12,10,7,3,1,0), (15,12,10,7,4,2,0),
               (17,15,12,7,4,2,1)):
        verify(w, lo)
```
