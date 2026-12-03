```python
from itertools import product
import numpy as np

# Normal form: alternating nonempty dihedral blocks, then an optional b.
# Each block is the minimal right <b>-coset representative of its length.
def block(d, r):
    return ("b" + d) * (r // 2) if r % 2 == 0 else d + ("b" + d) * (r // 2)

def dihedral(word, d, m):
    # The affine permutation u -> k + sign*u modulo m.
    k, sign = 0, 1
    for s in word:
        k, sign = (k + sign * (s == d)) % m, -sign
    return k, sign

tables = {}
for d, m, base in [('a', 4, 0), ('c', 6, 4)]:
    reps = [block(d, r) + 'b' * e for r in range(m) for e in range(2)]
    ids = {dihedral(v, d, m): i for i, v in enumerate(reps)}
    assert len(ids) == 2 * m
    table = []
    for v in reps:
        r, e = divmod(ids[dihedral(v + d, d, m)], 2)
        table.append(2 * (base + r if r else 0) + e)
    tables[d] = np.array(table, dtype=np.uint64)

def step(keys, s):
    if s == 'b':
        return keys ^ 1
    stack, tail = keys >> 1, keys & 1
    last = stack & 15
    same = ((last > 0) & (last < 4)) if s == 'a' else (last >= 5)
    r = np.where(same, last - (0 if s == 'a' else 4), 0)
    prefix = np.where(same, stack >> 4, stack)
    end = tables[s][2 * r + tail]
    return np.where(end >= 2, (prefix << 5) | end, (prefix << 1) | end)

def spell(key):
    key = int(key)
    stack, tail = divmod(key, 2)
    blocks = []
    while stack:
        stack, digit = divmod(stack, 16)
        assert digit in (1, 2, 3, 5, 6, 7, 8, 9)
        blocks.append(block('a', digit) if digit < 4 else block('c', digit - 4))
    return ''.join(reversed(blocks)) + 'b' * tail

def reduce_word(raw):
    key = np.array([0], dtype=np.uint64)
    for s in raw:
        key = step(key, s)
    return spell(key[0])

def scan(par, w):
    L = len(w)
    # A subword cannot have more alternating factor runs than w;
    # reserve one extra digit for computing a right generator transition.
    runs = ''.join(s for s in w if s != 'b')
    nblocks = 1 + sum(a != b for a, b in zip(runs, runs[1:]))
    assert 4 * (nblocks + 1) + 1 <= 64

    states = np.array([0], dtype=np.uint64)
    for s in w:
        states = np.union1d(states, step(states, s))
    N = len(states)

    k = states >> 1
    lens = (states & 1).astype(np.int32)
    digitlen = np.array([0, 1, 2, 3, -100, 1, 2, 3, 4, 5], dtype=np.int32)
    while k.any():
        lens += digitlen[k & 15]
        k >>= 4
    order = np.argsort(lens, kind='stable')
    keys, lens = states[order], lens[order]
    assert lens[0] == 0 and lens[-1] == L and spell(keys[-1]) == w
    bounds = [0] + np.bincount(lens).cumsum().tolist()
    assert bounds[1] == 1 and bounds[-2] == N - 1
    inv = np.empty(N, dtype=np.int32)
    inv[order] = np.arange(N, dtype=np.int32)
    jump = {}
    for s in 'abc':
        target = step(keys, s)
        ix = np.minimum(np.searchsorted(states, target), N - 1)
        jump[s] = np.where(states[ix] == target, inv[ix], np.int32(-1))
    last = np.where(keys & 1, 1, np.where(((keys >> 1) & 15) < 4, 0, 2))

    # For y=p*s reduced, its deletion endpoints are p and v*s for
    # every deletion endpoint v of p. Keep v*s even if the rise to y is >1.
    down = [np.empty((1, 0), dtype=np.int32)]
    deg = lens.copy()
    for r in range(1, L + 1):
        plo, lo, hi = bounds[r-1:r+2]
        row = np.empty((hi - lo, r), dtype=np.int32)
        for g, s in enumerate('abc'):
            ii = np.flatnonzero(last[lo:hi] == g)
            p = jump[s][lo + ii]
            assert ((plo <= p) & (p < lo)).all()
            row[ii, -1] = p
            if r > 1:
                row[ii, :-1] = jump[s][down[-1][p - plo]]
        assert row.min() >= 0 and row.max() < lo
        assert not (np.diff(np.sort(row, axis=1), axis=1) == 0).any()
        deg[:lo] += np.bincount(row.ravel(), minlength=lo)
        down.append(row)

    q = deg - L
    assert q.min() == 0 and q[-1] == 0
    pos = q > 0
    above = pos.copy()
    nearest = np.full(N, -1, dtype=np.int32)
    for r in range(L, 0, -1):
        plo, lo, hi = bounds[r-1:r+2]
        row = down[r]
        nearest[row[pos[lo:hi]].ravel()] = r
        targets = row[above[lo:hi]].ravel()
        above[targets[targets >= plo]] = True  # exactly the covers

    D = ~pos & (nearest >= 0)
    U = ~pos & ~D
    missed = U & above
    assert not (D & ~above).any()
    rises, counts = np.unique(nearest[D] - lens[D], return_counts=True)
    ud = 0
    witness = None
    for r in range(1, L + 1):
        plo, lo, hi = bounds[r-1:r+2]
        ii = np.flatnonzero(D[lo:hi])
        row = down[r][ii]
        bad = (row >= plo) & U[row]
        ud += int(bad.sum())
        if witness is None and bad.any():
            i, j = np.argwhere(bad)[0]
            witness = int(row[i, j]), int(lo + ii[i])
    assert bool(ud) == bool(missed.any())

    print(par, "w=" + w, "length", L, "interval", N, "positive", int(pos.sum()),
          "zeros", int((~pos).sum()), "zeros_below_positive", int((above & ~pos).sum()),
          "detected_by_min_rise", dict(zip(rises.tolist(), counts.tolist())),
          "undetected_below_positive", int(missed.sum()), "U_to_D_covers", ud, flush=True)
    if witness is not None:
        x, y = witness
        def upward(v):
            out = []
            for h in range(int(lens[v]) + 1, L + 1):
                out.extend((bounds[h] + np.flatnonzero((down[h] == v).any(axis=1))).tolist())
            return out
        z = next(v for v in upward(y) if pos[v])
        def record(v):
            return (spell(keys[v]) or 'e', int(lens[v]), int(deg[v]), int(q[v]))
        print("CERTIFICATE J=empty; (word,length,degree,defect): x,y,z",
              [record(v) for v in (x, y, z)], "all_upward_neighbors_of_x",
              [record(v) for v in upward(x)], flush=True)
    return np.array([N, pos.sum(), (~pos).sum(), (above & ~pos).sum(),
                     D.sum(), missed.sum(), ud], dtype=np.int64)

A, C = 'aba', 'cbcbc'
tops = []
for i, j, k in product(range(2), (1, 2), range(2)):
    raw = (A+C)*i + 'a' + (C+A)*j + 'b' + 'cbc' + (A+C)*k
    w = reduce_word(raw)
    tops.append((len(w), (i, j, k), w))
assert len({w for _, _, w in tops}) == 8
tot = sum(scan(par, w) for _, par, w in sorted(tops))
print("TOTAL interval_incidences,positive,zeros,zeros_below_positive,detected,"
      "undetected_below_positive,U_to_D_covers:", tot.tolist())
```
