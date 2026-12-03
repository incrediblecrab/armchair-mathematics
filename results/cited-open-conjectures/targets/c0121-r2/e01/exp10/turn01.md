```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np

def H(m):
    # Total coefficient mass <= 3^36 for the powers tested here.
    h = np.ones((1, 1, 1), dtype=np.int64)
    for i, power in enumerate(m):
        j = (i + 1) % 3
        for _ in range(power):
            shape = tuple(n + int(k in (i, j)) for k, n in enumerate(h.shape))
            g = np.zeros(shape, dtype=np.int64)
            for shift in ((), (i,), (i, j)):
                box = tuple(slice(int(k in shift), int(k in shift) + n)
                            for k, n in enumerate(h.shape))
                g[box] += h
            h = g
    assert int(h.sum()) == 3**sum(m)
    return h

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def slice0(h, m, a, s, b1, b2):
    vals = [0] * h.shape[0]  # ordered by -b0
    for d0 in range(h.shape[0]):
        d2 = d0 + a[1] + m[1] - s[1]
        d1 = d2 + a[0] + m[0] - s[0]
        if not (0 <= d1 < h.shape[1] and 0 <= d2 < h.shape[2]
                and d0 - d1 == a[2] + m[2] - s[2]):
            continue
        w = (int(h[d0, d1, d2]) * prod(C(n, k) for n, k in zip((d0,d1,d2),s))
             * C(s[1], b1+d1) * C(s[2], b2+d2))
        if w:
            for k in range(s[0]+1):
                vals[d0-k] += w*C(s[0], k)
    return [(q, vals[-q]) for q in range(1-len(vals), 1) if vals[-q]]

for m in [(1,1,1), (2,3,5), (1,4,12)]:
    result = slice0(H(m), m, (0,0,0), m, -m[1], -m[2])
    print("actual v0 slice: m=s=", m, "a=0, b1,b2=", (-m[1],-m[2]), result)
    if m == (1,1,1):
        assert result == [(-2,8),(-1,12),(0,4)]

# For fixed a,s all possible d run along one (1,1,1) line.
# Check every such line, before applying binomial weights. If all lines
# are LC with interval support, the omitted weights preserve LC, and
# summing against binom(s_j,b_j+d_j) is an ordinary LC convolution.
cases = middles = violations = gapped_lines = 0
examples = []
selected = {(1,1,1), (2,3,5), (1,4,12), (12,12,12)}
for m in product(range(13), repeat=3):
    if m != min(m, m[1:]+m[:1], m[2:]+m[:2]):
        continue
    h = H(m)
    cases += 1
    pos = h > 0
    starts = pos.copy()
    starts[1:,1:,1:] &= ~pos[:-1,:-1,:-1]
    i,j,k = np.nonzero(starts)
    ids = (j-i+h.shape[0])*(h.shape[0]+h.shape[2]+1) + k-i+h.shape[0]
    _, cnt = np.unique(ids, return_counts=True)
    gaps = int((cnt > 1).sum())
    gapped_lines += gaps
    if gaps and len(examples) < 8:
        examples.append(("gap in H", m, gaps))

    left, mid, right = h[:-2,:-2,:-2], h[1:-1,1:-1,1:-1], h[2:,2:,2:]
    mask = (left > 0) & (right > 0)
    middles += int(mask.sum())
    if not mask.any():
        continue
    l, c, r = (x[mask].astype(object) for x in (left, mid, right))
    sq, cross = c*c, l*r
    bad = np.flatnonzero(sq < cross)
    violations += len(bad)
    if len(bad) and len(examples) < 8:
        idx = int(bad[0])
        d = tuple(int(axis[idx])+1 for axis in np.nonzero(mask))
        examples.append(("H defect (not yet a Laurent defect)", m, d,
                         tuple(int(v[idx]) for v in (l,c,r))))
    if m in selected:
        idx = min(range(len(c)), key=lambda t: Fraction(sq[t],cross[t]))
        d = tuple(int(axis[idx])+1 for axis in np.nonzero(mask))
        print("minimum H ratio", m, d, Fraction(sq[idx],cross[idx]),
              "H triple", tuple(int(v[idx]) for v in (l,c,r)))
print("power triples up to cyclic symmetry:", cases, "positive-neighbor tests:", middles,
      "strict H defects:", violations, "gapped H lines:", gapped_lines, "examples:", examples)
```
