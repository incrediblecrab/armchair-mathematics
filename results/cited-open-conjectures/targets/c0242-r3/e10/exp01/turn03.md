```python
from math import comb, isqrt
from functools import lru_cache
from time import monotonic
from itertools import groupby
import numpy as np

n, mid = 8278, 4139

def interval(a, b):
    return ((1 << (b-a+1))-1) << a if a <= b else 0

def positions(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def runs(s):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(positions(s)),
                                                lambda z: z[1]-z[0])
            for g in [[v for _, v in it]]]

free = interval(133, 2068) | interval(2072, 4072)
assert free.bit_count() == 3937
bands = {}
for p in range(isqrt(n)+1, n+1):
    if any(p % d == 0 for d in range(2, isqrt(p)+1)):
        continue
    a, h = divmod(n, p)
    if h < 3:
        continue
    bands[p] = sum(interval(b*p, min(mid-1, b*p+h)) for b in range(a+1))

def join(p, active):
    ks = list(positions(active))
    m, a, h = len(ks), n//p, n%p
    cut = m//2
    cols = []
    for k in ks:
        b, u = divmod(k, p)
        w = (-1)**k * comb(a, b) * comb(h, u) % p
        x = (n-2*k) % p
        cols.append(tuple(w*pow(x, j, p) % p for j in range(4)))

    # D=left-right is ternary. Join its two halves on odd moments.
    # Only its nonzero mask matters for the subsequent even-moment test.
    def odd(part, sign):
        y = np.zeros(1, np.int32)
        z = np.zeros(1, np.int32)
        mask = np.zeros(1, np.int32)
        for i, (_, c, _, d) in enumerate(part):
            c, d = sign*c, sign*d
            y = np.concatenate((y, (y+c)%p, (y-c)%p))
            z = np.concatenate((z, (z+d)%p, (z-d)%p))
            nz = mask | (1 << i)
            mask = np.concatenate((mask, nz, nz))
        return y*p+z, mask

    lk, lm = odd(cols[:cut], 1)
    rk, rm = odd(cols[cut:], -1)
    ix = np.argsort(rk)
    rk, rm = rk[ix], rm[ix]
    lo = np.searchsorted(rk, lk)
    hi = np.searchsorted(rk, lk, side="right")
    count = int((hi.astype(np.int64)-lo).sum())
    if count > 4_000_000:
        return active, count, "deferred"

    # On a differing pair S=1; elsewhere S=0 or 2. Each table maps
    # an even-moment signature to the union of supports realizing it.
    def even(part, sign):
        e0, e2 = [0], [0]
        for c, _, d, _ in part:
            e0 += [(x+c)%p for x in e0]
            e2 += [(x+d)%p for x in e2]
        full = len(e0)-1
        @lru_cache(maxsize=256)
        def choices(nz):
            tab = {}
            avail = full ^ nz
            s = avail
            while True:
                k = (sign*(e0[nz]+2*e0[s]) % p)*p + sign*(e2[nz]+2*e2[s]) % p
                tab[k] = tab.get(k, 0) | nz | s
                if s == 0:
                    return tab
                s = (s-1) & avail
        return choices

    left, right = even(cols[:cut], 1), even(cols[cut:], -1)
    seen, keep, full = set(), 0, (1 << m)-1
    for i in np.flatnonzero(hi != lo):
        A = int(lm[i])
        for raw in rm[lo[i]:hi[i]]:
            B = int(raw)
            nz = A | (B << cut)
            if nz in seen:
                continue
            seen.add(nz)
            L, R = left(A), right(B)
            for key in L.keys() & R.keys():
                keep |= L[key] | (R[key] << cut)
            if keep == full:
                return active, count, "all layers possible"
    return sum(1 << ks[i] for i in positions(keep)), count, "exhausted"

start = monotonic()
checked = {}
passes = removed = 0
while monotonic()-start < 220:
    todo = [(s.bit_count(), -p, s) for p, band in bands.items()
            if (s := band & free) and checked.get(p) != s]
    if not todo:
        break
    m, neg, s = min(todo)
    if m > 25:
        break
    p = -neg
    kept, count, status = join(p, s)
    assert kept & ~s == 0
    checked[p] = s
    free &= ~(s ^ kept)
    passes += 1
    removed += (s ^ kept).bit_count()
    if m >= 21 or passes % 25 == 0:
        print("join", p, "pairs", m, "odd matches", count, status,
              "removed", (s ^ kept).bit_count(), "remaining", free.bit_count(), flush=True)

todo = sorted((s.bit_count(), p) for p, band in bands.items()
              if (s := band & free) and checked.get(p) != s)
print("passes", passes, "removed pairs", removed, "pairs left", free.bit_count())
print("remaining inclusive intervals", runs(free))
print("next joins", todo[:16])
```
