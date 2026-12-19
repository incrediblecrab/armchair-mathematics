```python
from math import comb
from functools import lru_cache
import numpy as np
from sympy import primerange

n, m = 8241, 8238
six = [(-1)**j * comb(6, j) for j in range(7)]
patterns = [b for b in range(128)
            if sum(v * ((b >> j) & 1) for j, v in enumerate(six)) % 1373 == 0]
assert patterns == [0, 127]
print("mod 1373 seven-bit masks:", patterns, flush=True)

def setbits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x -= t

copies = [sum(1 << (1373*j+s) for j in range(7)) for s in range(4)]
known = set(setbits(sum(copies)))
states = [sum(copies[s] for s in setbits(b)) for b in range(0, 16, 2)]

@lru_cache(None)
def rows(h, p):
    q, r = divmod(m, h)
    a = np.zeros((n+1, 4), dtype=np.int32)
    cs = np.array([(-1)**i * comb(r, i) % p for i in range(r+1)], dtype=np.int32)
    for j in range(q+1):
        for s in range(4):
            k = j*h+s
            a[k:k+r+1, s] += ((-1)**j * comb(q, j) % p) * cs
    return a % p

def sums(a, pos, p):
    t = np.empty((1 << len(pos), 4), dtype=np.int32)
    t[0] = 0
    for j, k in enumerate(pos):
        z = 1 << j
        t[z:2*z] = (t[:z] + a[k]) % p
    return t

def keys(t, p):
    z = t[:, 0].astype(np.int64)
    for j in (1, 2, 3):
        z = z*p + t[:, j]
    return z

def expand(h, p, extra=()):
    global states, known
    a = rows(h, p)
    q, r = divmod(m, h)
    support = {k for j in range(q+1) for k in range(j*h, j*h+r+4)}
    free = sorted(support-known)
    mid = len(free)//2
    left, right = free[:mid], free[mid:]
    assert max(map(len, (left, right))) <= 20, (h, len(free))
    lk = keys(sums(a, left, p), p)
    order = np.argsort(lk, kind="stable")
    lk = lk[order]
    rs = sums(a, right, p)
    hits = []
    cache = {}
    for x in states:
        base = tuple(map(int, a[list(setbits(x))].sum(axis=0) % p))
        if base not in cache:
            targets = keys((-rs - np.array(base, dtype=np.int32)) % p, p)
            lo = np.searchsorted(lk, targets)
            hi = np.searchsorted(lk, targets, side="right")
            ext = []
            for v in np.flatnonzero(lo != hi):
                rv = sum(1 << right[j] for j in setbits(int(v)))
                for u in order[lo[v]:hi[v]]:
                    ext.append(rv | sum(1 << left[j] for j in setbits(int(u))))
            cache[base] = ext
        hits.extend(x | y for y in cache[base])
    known |= support
    raw = len(hits)
    for hh, pp in extra:
        aa = rows(hh, pp)
        assert set(np.flatnonzero(aa.any(axis=1))) <= known
        hits = [x for x in hits if not (aa[list(setbits(x))].sum(axis=0) % pp).any()]
    states = hits
    assert 0 in states
    print("h,p", h, p, "new bits", len(free), "matches", raw,
          "after extra", len(states), flush=True)

def checkpoint(label, e, c):
    def block(x, start, width):
        return hex((x >> start) & ((1 << width)-1))
    print(label, "e,c =", e, c, "; triples: left, center, right (LSB at start)")
    for x in states:
        print(block(x, 0, e), block(x, c, n-2*c+1), block(x, n-e+1, e))
    print(flush=True)

last = m+1
for h in reversed(list(map(int, primerange(8147, m+1)))):
    expand(h, h, [(8192, 2)] if h < 8192 < last else [])
    last = h
assert last == 8147
checkpoint("outer", n-8147+1, 4119)
for p in (4111, 4099, 4093, 4091, 4079, 4073):
    expand(p, p)
checkpoint("paired", n-2*4073+1, 4073)
```
