```python
from itertools import combinations
from math import comb
import sys
import numpy as np

P = 2**31 - 1
T0, T1 = 273, 2048
H0 = 15*T0 + 2
step = np.array([comb(30, j) for j in range(31)], dtype=np.int64)

def binom_row(n):
    v = 1
    for k in range(n + 1):
        yield v
        v = v * (n-k) // (k+1)

def triples(start, m):
    return np.array(list(combinations(range(start, m, 2), 3)), dtype=np.intp).T.copy()

def sums(v, I):
    return v[I[0]] + v[I[1]] + v[I[2]]

def verify(t, m, E, O):
    h = 15*t + 2
    L = 2*m
    both = []
    for s in (h, h-1):
        b = [0]*L
        for k, c in enumerate(binom_row(2*s)):
            b[(k-s) % L] += c
        both.append((sum(b[a] for a in E), sum(b[a] for a in O)))
    if any(x != y for x, y in both):
        return False
    R = {a % L for x in E+O for a in (x, -x)}
    moments = [0]*4
    for k, c in enumerate(binom_row(2*h)):
        if (k-h) % L in R:
            u = -c if k % 2 else c
            for j in range(4):
                moments[j] += u
                u *= k
    assert moments == [0]*4
    print("CERTIFICATE", "t,m,n,E,O", t, m, 2*h, E, O,
          "common sums in hex", [hex(x) for x, _ in both],
          "paper moments", moments, flush=True)
    return True

s0 = H0-1
initial = np.fromiter((c % P for c in binom_row(2*s0)), dtype=np.int64)
offset = np.arange(-s0, s0+1, dtype=np.int64)
blocks = profiles = one = two = 0
for m in range(10, 81):
    L = 2*m
    E, O = triples(2, m), triples(1, m)
    ne, no = E.shape[1], O.shape[1]
    b = np.zeros(L, dtype=np.int64)
    np.add.at(b, offset % L, initial)
    b %= P
    for t in range(T0, T1+1):
        # b = B_(h-1); v = B_h. All convolution sums fit in int64:
        # the 15-step kernel is nonnegative with coefficient sum 2^30.
        v = (2*b + np.roll(b, 1) + np.roll(b, -1)) % P
        ex, ox = sums(v, E) % P, sums(v, O) % P
        tags = np.concatenate((2*ex, 2*ox+1))
        tags.sort()
        ix = np.flatnonzero(((tags[:-1] & 1) == 0) & (tags[1:] == tags[:-1]+1))
        for r in tags[ix] // 2:
            ei, oi = np.flatnonzero(ex == r), np.flatnonzero(ox == r)
            one += len(ei)*len(oi)
            ey, oy = sums(b, E[:, ei]) % P, sums(b, O[:, oi]) % P
            for i, j in zip(*np.nonzero(ey[:, None] == oy[None, :])):
                two += 1
                e = tuple(map(int, E[:, ei[i]]))
                o = tuple(map(int, O[:, oi[j]]))
                if verify(t, m, e, o):
                    sys.exit(0)
        blocks += 1
        profiles += ne*no
        b = np.convolve(np.pad(b, 15, mode="wrap"), step, mode="valid") % P
    if m in (20, 40, 60, 80):
        print("cumulative m=10..", m, "t=", (T0, T1), "blocks", blocks,
              "profile choices", profiles, "first-coordinate modular hits", one,
              "two-coordinate modular hits", two, flush=True)
```
