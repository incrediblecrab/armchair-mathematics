```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb
import numpy as np
import sympy as sp

# Independent audit at an interior point of the fixed-total sweep.
# Compute ranks of actual subsets, then use Propositions 4.6 and 4.7
# directly on the uncompressed lattice, without using flag counts.
def side_ranks(q, u, v):
    blocks = [t for t in combinations(range(q), 4) if reduce(xor, t) == 0]
    through = [t for t in blocks if 0 in t][:u]
    away = [t for t in blocks if 0 not in t][:v]
    assert len(through) == u and len(away) == v
    marks = {sum(1 << i for i in t) for t in through + away}
    def rank(mask):
        return 3 if mask in marks else min(4, mask.bit_count())
    return tuple(np.fromiter((rank((i << 1) | b) for i in range(1 << (q-1))),
                             dtype=np.int8) for b in (0, 1))

def parallel_ranks(a, b):
    a0, a1 = a
    b0, b1 = b
    r0 = a0[:, None] + b0 - ((a0 == a1)[:, None] & (b0 == b1))
    r1 = a1[:, None] + b1 - 1
    return np.concatenate((r0.ravel(), r1.ravel()))

def explicit_H(R):
    N = len(R)
    flat = np.ones(N, dtype=bool)
    for j in range(N.bit_length()-1):
        view = (-1, 2, 1 << j)
        r = R.reshape(view)
        flat.reshape(view)[:, 0, :] &= r[:, 0, :] < r[:, 1, :]
    idx = np.flatnonzero(flat)
    ranks = R[idx]
    levels = [idx[ranks == k].tolist() for k in range(8)]
    assert levels[0] == [0] and levels[7] == [N-1]
    F = {0: (1,)}
    def below(mask):
        if (1 << mask.bit_count()) > len(F):
            yield from (p for s, p in F.items() if s & mask == s)
        else:
            s = (mask-1) & mask
            while s:
                p = F.get(s)
                if p is not None:
                    yield p
                s = (s-1) & mask
            yield F[0]
    for r in range(1, 8):
        for mask in levels[r]:
            sums = [[0]*(k+1) for k in range(r)]
            for p in below(mask):
                row = sums[len(p)-1]
                for j, c in enumerate(p):
                    row[j] += c
            aug = [0]*(r+1)
            for k, row in enumerate(sums):
                d = r-k
                for j, c in enumerate(row):
                    w = c if d % 2 else -c
                    for l in range(d+1):
                        aug[j+l] += w
            F[mask] = tuple(aug)
    h = aug[:]
    for k, row in enumerate(sums):
        d = 7-k
        for j, c in enumerate(row):
            h[d+j] += (-1)**d*c
    assert h.pop() == 0 and h == h[::-1]
    return tuple(map(len, levels)), tuple(h)

u, z = sp.symbols("u z")
R = parallel_ranks(side_ranks(8, 4, 3), side_ranks(16, 35, 105))
for delete, g0, slope in [
    (False, (8820, 387519, 1365650, 327013), (0, 6136, 32136, 9408)),
    (True, (7980, 361867, 1290775, 310255), (56, 8272, 38507, 10980))
]:
    levels, h = explicit_H(R[:len(R)//2] if delete else R)
    g = tuple(a+4*b for a,b in zip(g0,slope))
    assert h == tuple(sum(g[j]*comb(6-2*j,i-j) for j in range(4)
                          if 0 <= i-j <= 6-2*j) for i in range(7))
    print("explicit audit: delete, flat counts, H ascending:",delete,levels,h)
    G = sum((a+u*b)*z**j for j,(a,b) in enumerate(zip(g0,slope)))
    D = sp.Poly(sp.discriminant(G,z),u)
    print("discriminant in u, descending:",D.all_coeffs())
    print("real root isolators with multiplicities:",D.intervals(eps=sp.Rational(1,8)))
    print("roots in [0,7], endpoint discriminants:",D.count_roots(0,7),
          D.eval(0),D.eval(7))
```
