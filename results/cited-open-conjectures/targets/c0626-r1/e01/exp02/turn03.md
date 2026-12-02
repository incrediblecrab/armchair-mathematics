```python
from collections import Counter
from math import comb
import numpy as np

# Independent indexed-subsequence DP at q=4, r=8. After each surviving
# six-marker prefix, test all 1024 possible last terms, not just the
# normalized alphabet. Counts fit in int64 since there are only 23 terms.
r, q, M = 8, 4, 12
I = np.arange(256)
F = np.zeros((M+1, 256, q), dtype=np.int64)
F[0, 0, 0] = 1

def append(f, w, c):
    out = f.copy()
    out[1:] += np.roll(f[:-1, I ^ w, :], c, axis=2)
    return out

for i in range(r):
    for c in (0, 1):
        F = append(F, 1 << i, c)
assert F[M, 0, 0] == 0

alphabet = sorted({(u ^ v, c) for u in range(8) for v in (0, 255)
                   if (u ^ v).bit_count() in (0, 1, 2, 7, 8)
                   for c in range(q)})
levels = [0]*7
minima = Counter()
best = None

def visit(f, start, prefix):
    global best
    levels[len(prefix)] += 1
    if len(prefix) == 6:
        counts = f[M-1][:, [0, 3, 2, 1]]
        w, c = map(int, np.unravel_index(counts.argmin(), counts.shape))
        value = int(counts[w, c])
        minima[value] += 1
        if best is None or value < best[0]:
            best = (value, prefix+((w,c),))
        return
    for i in range(start, len(alphabet)):
        w, c = alphabet[i]
        if f[M-1, w, -c % q] == 0:
            visit(append(f,w,c), i, prefix+((w,c),))

visit(F, 0, ())
print("normalized prefix counts:", levels)
print("unrestricted last-term tests:", 1024*levels[-1])
print("minimum extension count per prefix, histogram:", sorted(minima.items()))
value, seq = best
print("least extension count and one attaining marker list:", value, seq)

# Break the best extension's count down into the original 128 masks.
contributions = []
for p in range(128):
    w = c = 0
    for i, (wi, ci) in enumerate(seq):
        if p >> i & 1:
            w ^= wi
            c += ci
    d = w.bit_count()
    z = M-p.bit_count()-d
    if z % 2 == 0 and 0 <= z//2 <= r-d:
        t = z//2
        n = comb(r-d,t)*sum(comb(d,b) for b in range((-t-c)%q,d+1,q))
        if n:
            contributions.append((p,n))
assert sum(n for _, n in contributions) == value
print("nonzero (marker mask, indexed count):", contributions)
```
