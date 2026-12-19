```python
from itertools import product
from collections import Counter
import numpy as np

def rank(rows):
    pivots = {}
    for row in rows:
        x = int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)

def check(t):
    s = len(t)
    m = 1 << s
    D = m // 2
    q = np.array([1 << j for j, tj in enumerate(t) for _ in range(tj - (j == 0))])
    grid = np.array(list(product(*(range(m // int(qi)) for qi in q))))
    messages = np.array([(u, *v) for u in range(m) for v in grid])
    messages[:, 1:] *= q  # Store actual ring slopes.
    gray = np.array([[(w >> (s-1)) ^ ((w & h).bit_count() & 1)
                      for h in range(D)] for w in range(m)], dtype=np.uint8)

    # In F2[X]/(X^(D+1)), bit j of W is [X^(2^j)](1+X)^W.
    # A forward difference in u multiplies the generating function by X;
    # one in v_i multiplies it by (1+X)^(q_i*a_i)-1, divisible by X^q_i.
    # Thus Newton interpolation spans every message row by the rows below.
    R = messages[messages.sum(axis=1) <= D]
    values = (R[:, :1] + R[:, 1:] @ grid.T) % m
    rows = gray[values].reshape(len(R), -1)
    small = grid[grid @ q <= D]
    small_values = (R[:, :1] + R[:, 1:] @ small.T) % m
    small_bits = ((small_values[:, :, None] >> np.arange(s)) & 1).reshape(len(R), -1)
    print("parameters, length, size, rank:", t, rows.shape[1], len(messages), rank(rows))
    print("cutoff shape, rank:", small_bits.shape, rank(small_bits))

    # Each candidate f must make f XOR g ring-affine for every probe g.
    # Its only possible affine interpolant is determined at 0 and the e_i.
    def high_or_complement(X):
        return (np.isin(X[:, 0], [0, D, D-1, m-1]) &
                ((X[:, 1:] % D) == 0).all(axis=1))

    # These are genuine stabilizers: XOR with m-1 sends W to -1-W, and
    # toggling a top bit by an affine parity adds D times that parity.
    proven = {tuple(x) for x in messages[high_or_complement(messages)]}
    survivors = messages
    units = np.eye(len(q), dtype=int) * q
    probes = [np.r_[0, q], np.r_[1, units[0]], np.r_[1, 0*q]]
    probes += [np.r_[u, v] for u in range(m) for v in units]
    probes += list(messages[np.random.default_rng(2026).integers(len(messages), size=64)])
    for g in probes:
        before = len(survivors)
        c = survivors[:, 0] ^ g[0]
        slopes = ((((survivors[:, :1] + survivors[:, 1:]) % m) ^
                   ((g[0] + g[1:]) % m)) - c[:, None]) % m
        for a in small:
            if a.sum() < 2:
                continue
            actual = ((survivors[:, 0] + survivors[:, 1:] @ a) % m) ^ int((g[0] + g[1:] @ a) % m)
            keep = actual == (c + slopes @ a) % m
            survivors, c, slopes = survivors[keep], c[keep], slopes[keep]
        if len(survivors) < before:
            print("probe (intercept, actual slopes), remaining:", g.tolist(), len(survivors))
        if len(survivors) == len(proven):
            break
    assert {tuple(x) for x in survivors} == proven
    print("exact kernel size:", len(proven))

    # The kernel generators evaluate as 1, the six a_i parities, and parity(h).
    label = 2 * ((grid % 2) @ (1 << np.arange(len(q))))[:, None]
    label = (label + [h.bit_count() % 2 for h in range(D)]).ravel()
    profile = Counter()
    for b in np.unique(label):
        coords = np.flatnonzero(label == b)
        profile[(len(coords), rank(rows[:, coords]))] += 1
    print("(block size, punctured rank): multiplicity", dict(profile), flush=True)

for t in [(3, 4, 0), (2, 1, 2, 2)]:
    check(t)
```
