```python
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import defaultdict
from math import factorial
import numpy as np

def blocks(c, a, w, b, v):
    right = b + a + c
    middle_left = right - 1
    upper_left = middle_left + w - 2
    return ([(upper_left, upper_left + v - 1)] * b
            + [(middle_left, middle_left + w - 1)] * a
            + [(i, right) for i in range(b + a + 1, right + 1)])

def endpoints(rows):
    return (tuple(r - i + 1 for i, (_, r) in enumerate(rows, 1)),
            tuple(l - i for i, (l, _) in enumerate(rows, 1) if l > i))

def shape_counts(rows):
    cells = [(i, j) for i, (l, r) in enumerate(rows) for j in range(l, r + 1)]
    d = len(cells)
    assert d < 64
    bits = {p: 1 << k for k, p in enumerate(cells)}
    masks = np.array([0], dtype=np.uint64)
    moves = []
    for i, j in cells:
        x = np.uint64(bits[i, j])
        pred = np.uint64(bits.get((i - 1, j), 0) | bits.get((i, j - 1), 0))
        masks = np.concatenate((masks, masks[(masks & pred) == pred] | x))
        moves.append((x, pred))
    edges = []
    for x, pred in moves:
        src = np.flatnonzero(((masks & x) == 0) & ((masks & pred) == pred))
        dst = np.searchsorted(masks, masks[src] | x)
        edges.append((src, dst))
    # In one pass, the cells added to an ideal are processed in their unique
    # row-major order. Thus each eligible larger ideal is reached once.
    counts = [0]
    f = np.zeros(len(masks), dtype=object)
    f[0] = 1
    for _ in range(d + 1):
        for src, dst in edges:
            f[dst] += f[src]
        counts.append(f[-1])
    assert counts[1:3] == [1, len(masks)]
    return counts

def coefficients(counts):
    d = len(counts) - 2
    diffs = counts[:]
    D = factorial(d)
    scaled = [0] * (d + 1)
    falling = [1]
    derivative = Fraction(0)
    for k in range(d + 1):
        C = diffs[0]
        if k:
            derivative += Fraction((-1)**(k-1) * C, k)
        for j, p in enumerate(falling):
            scaled[j] += C * (D // factorial(k)) * p
        falling = [a - k*b for a, b in zip([0]+falling, falling+[0])]
        diffs = [y-x for x, y in zip(diffs, diffs[1:])]
    assert diffs == [0] and scaled[0] == 0 and Fraction(scaled[1], D) == derivative
    return derivative, [j for j in range(1, d+1) if scaled[j] <= 0]

def joint_table(rows, t):
    l, r = rows[0]
    prev = {(s[-2:], s): 1 for s in combinations_with_replacement(range(t), r-l+1)}
    for lo, hi in rows[1:]:
        nxt = defaultdict(int)
        for u in combinations_with_replacement(range(t), hi-lo+1):
            for (first, s), n in prev.items():
                if all(s[j-l] <= u[j-lo] for j in range(max(l,lo), min(r,hi)+1)):
                    nxt[first, u] += n
        l, r, prev = lo, hi, nxt
    result = defaultdict(int)
    for (first, last), n in prev.items():
        result[first, last[:2]] += n
    return result

def seam_check(rows, b, a, t):
    top, mid, bot = (joint_table(s, t) for s in
                     (rows[:b], rows[b:b+a], rows[b+a:]))
    U, L = defaultdict(int), defaultdict(int)
    for (_, pair), n in top.items():
        U[pair] += n
    for (pair, _), n in bot.items():
        L[pair] += n
    le = lambda x, y: all(a <= b for a, b in zip(x,y))
    return sum(n * sum(v for p,v in U.items() if le(p, high))
                 * sum(v for p,v in L.items() if le(low, p))
               for (high, low), n in mid.items())

seed = (5,3,5,2,4)
cases = [seed] + [tuple(x + (delta if i == q else 0) for i,x in enumerate(seed))
                  for q in range(5) for delta in (-1,1)]
for params in cases:
    c,a,w,b,v = params
    rows = blocks(*params)
    counts = shape_counts(rows)
    deriv, nonpositive = coefficients(counts)
    if params == seed:
        assert endpoints(rows) == ((15,14,11,10,9,5,4,3,2,1),(11,10,6,5,4))
        direct = [seam_check(rows,b,a,t) for t in (2,3,4)]
        assert direct == counts[2:5]
        print("seed independent joint seam counts F(2..4):", direct)
    print(params, "cells", len(counts)-2, "F'(0)", deriv,
          "nonpositive degrees > 0", nonpositive, flush=True)
```


