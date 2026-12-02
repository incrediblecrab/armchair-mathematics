```python
from fractions import Fraction
from math import comb
import numpy as np

def strict_chains(k, mask):
    N = 2*k + 2
    mu = tuple(2*i-1 + ((mask >> (i-1)) & 1) for i in range(k, 0, -1))
    lam = tuple(d for d in range(N, 0, -1) if d not in mu)
    inner = mu + (0, 0)
    m = sum(lam) - sum(mu)

    # Encode each strict partition by its set of positive parts.
    # Rowwise containment is equivalent to dominance of every suffix count.
    masks = np.arange(1 << N, dtype=np.int32)
    height = np.zeros(len(masks), dtype=np.int8)
    keep = np.ones(len(masks), dtype=bool)
    for d in range(N, 0, -1):
        height += ((masks >> (d-1)) & 1).astype(np.int8)
        keep &= (sum(a >= d for a in mu) <= height) & (height <= sum(a >= d for a in lam))
    mids = int(np.count_nonzero(keep & (height == k+1)))
    states = masks[keep]
    assert states[0] == sum(1 << (d-1) for d in mu)
    assert states[-1] == sum(1 << (d-1) for d in lam)

    # Group legal one-cell additions by cell in row-major order.
    height = np.zeros(len(states), dtype=np.int8)
    edges = {}
    for d in range(N, 0, -1):
        present = ((states >> (d-1)) & 1).astype(bool)
        removable = present if d == 1 else present & ((states & (1 << (d-2))) == 0)
        step = 1 if d == 1 else 1 << (d-2)
        for row, (lo, hi) in enumerate(zip(inner, lam)):
            if lo < d <= hi:
                dst = np.flatnonzero(removable & (height == row))
                src = np.searchsorted(states, states[dst] - step)
                assert np.array_equal(states[src], states[dst] - step)
                edges[row, d] = (src, dst)
        height += present
    sweep = [edges[key] for key in sorted(edges)]

    # Each comparable pair is visited exactly once in a complete sweep:
    # add its difference in row-major order. Subtract the empty addition.
    v = np.zeros(len(states), dtype=object)
    v[0] = 1
    c = [0]
    for j in range(1, m+1):
        old = v.copy()
        for src, dst in sweep:
            v[dst] += v[src]
        v -= old
        c.append(v[-1])
    assert c[1] == 1 and c[2] + 2 == len(states) and c[m] > 0
    ell = sum((Fraction((-1)**(j-1)*c[j], j) for j in range(1, m+1)), Fraction())
    return m, len(states), mids, c[m], ell

for k, largest_subtotal in ((8, Fraction(-4471387,4512611027925)),
                            (9, Fraction(-158705269,667866432132900))):
    target = Fraction(1, (2*k+3)*comb(2*k+2,k+1))
    for mask, subtotal in ((0, largest_subtotal), (1, -target)):
        m, ideals, mids, extensions, ell = strict_chains(k, mask)
        print("k", k, "mask", mask, "cells", m, "ideals", ideals,
              "length-k+1 ideals", mids, "linear extensions", extensions,
              "strict-chain linear coefficient", ell,
              "target minus subtotal", target-subtotal, flush=True)
        assert ell == target-subtotal
```
