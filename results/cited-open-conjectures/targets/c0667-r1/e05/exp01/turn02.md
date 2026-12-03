```python
import os, json, tempfile, shutil, ctypes.util
from pathlib import Path
from math import isqrt
from fractions import Fraction

work = Path(tempfile.mkdtemp(prefix="resonant_comets_"))
print("workspace:", work, "C++:", shutil.which("g++"),
      "GMP:", ctypes.util.find_library("gmp"), flush=True)

def comet(n, j):
    # All orders in this hypothesis are even. Reflection gives half-paths
    # with last diagonal +1 and -1. Their top roots strictly interlace:
    # the reduced full path has positive off-diagonals and the two half
    # matrices differ by a rank-one update at a cyclic endpoint.
    h = n//2 - j
    D = (j-1)**(h-1) if j >= 3 else 1
    bits = max(42, D.bit_length()+25)
    Q = 1 << bits
    R = Q << 28
    R2 = R*R

    def pd_exact(m, s):
        if m <= 0:
            return False
        # Scaled leading minors, starting at the reflection edge. The
        # j terminal leaves are eliminated from the final hub diagonal.
        prev, cur = 1, m-s*Q
        for _ in range(h-1):
            if cur <= 0:
                return False
            prev, cur = cur, m*cur - Q*Q*prev
        return m*cur - j*Q*Q*prev > 0

    def pd(m, s):
        if m <= 0:
            return False
        z = m << 28
        lo = hi = z - s*R
        for _ in range(h-1):
            if hi <= 0:
                return False
            if lo <= 0:
                return pd_exact(m, s)
            lo, hi = z-(R2+lo-1)//lo, z-R2//hi
        lo -= (j*R2+z-1)//z
        hi -= j*R2//z
        if lo > 0:
            return True
        if hi <= 0:
            return False
        return pd_exact(m, s)

    if j >= 3:
        mid = isqrt((j*Q)**2//(j-1))
        rad = 2*((Q+D-1)//D)+2
        a, b = max(0, mid-rad), mid+rad
    else:
        a, b = 0, 4*Q
    roots = []
    for s in (1, -1):
        l, r = a, b
        assert not pd(l, s) and pd(r, s), (n, j, s, l, r)
        while r-l > 1:
            m = (r+l)//2
            if pd(m, s):
                r = m
            else:
                l = m
        roots.append(l)
    u, v = roots
    assert u-v > 1
    return bits, u, v

data = {}
winners = {}
for n in range(22, 200, 2):
    rows = [comet(n, j) for j in range(n//2)]
    data[n] = rows
    bounds = [(Fraction(a-b-1, 1<<p), Fraction(a-b+1, 1<<p))
              for p, a, b in rows]
    best = min(range(len(rows)), key=lambda j: bounds[j][1])
    assert all(best == j or bounds[best][1] < lo
               for j, (lo, hi) in enumerate(bounds)), (n, best)
    winners[n] = best
    if n == 36:
        p, a, b = rows[best]
        assert a == 215924581386641529670810 >> (76-p)
        assert b == 215924580374243096950716 >> (76-p)
(work/"comparators.json").write_text(json.dumps({"roots": data, "winners": winners}))
print("orders, comet parameters isolated:",
      len(data), sum(map(len, data.values())))
print("optimal j: inclusive even-order runs")
for j in sorted(set(winners.values())):
    ns = [n for n in winners if winners[n] == j]
    assert ns == list(range(ns[0], ns[-1]+1, 2))
    print(j, ns[0], ns[-1])
print("n=198 winner (bits, floor scaled lambda1, floor scaled lambda2):",
      data[198][winners[198]])
```
