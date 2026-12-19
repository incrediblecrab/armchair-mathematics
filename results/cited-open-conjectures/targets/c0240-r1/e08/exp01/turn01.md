```python
from math import gcd
from collections import Counter
import numpy as np

def affine_reps(h, d):
    q = 1 << h
    full = q - 1
    half = h // 2
    low = (1 << half) - 1
    tables = []
    for u in range(1, h):
        if gcd(u, h) != 1:
            continue
        tabs = []
        for start, width in ((0, half), (half, h - half)):
            tab = [0] * (1 << width)
            for x in range(1, len(tab)):
                bit = x & -x
                tab[x] = tab[x ^ bit] | (1 << ((start + bit.bit_length() - 1) * u % h))
            tabs.append(tab)
        tables.append(tabs)
    seen = bytearray(q)
    reps = []
    x = (1 << d) - 1
    while x < q:
        if not seen[x]:
            reps.append(x)
            for lo, hi in tables:
                y = lo[x & low] | hi[x >> half]
                start = y
                while True:
                    seen[y] = 1
                    y = ((y << 1) & full) | (y >> (h - 1))
                    if y == start:
                        break
        t = x & -x
        z = x + t
        x = z | (((x ^ z) >> 2) // t)
    from math import comb
    assert seen.count(1) == comb(h, d)
    return reps

def cyclic_codes(h, k):
    codes = []
    for p in range((1 << k) + 1, 2 << k, 2):
        v, cols = 1, []
        for j in range(h):
            cols.append(v)
            v <<= 1
            if v >> k:
                v ^= p
        if v == 1:
            codes.append(np.array(cols, dtype=np.int32))
    return codes

def is_basis(cols):
    a = cols.copy()
    ok = np.ones(len(a), dtype=bool)
    for j in range(a.shape[1]):
        v = a[:, j].copy()
        ok &= v != 0
        pivot = (v & -v)[:, None]
        rest = a[:, j+1:]
        rest ^= np.where(rest & pivot, v[:, None], 0)
    return ok

pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)

def run(h, d):
    # Bit j of D means omitted position j is in the host D = G\B.
    reps = affine_reps(h, d)
    q, b = 1 << h, h - d
    s, k = 1 << d, min(b, d)
    codes = cyclic_codes(h, k)
    js = np.arange(h, dtype=np.uint32)
    counts, examples = Counter(), []
    for off in range(0, len(reps), 384):
        D = np.array(reps[off:off+384], dtype=np.uint32)
        bits = ((D[:, None] >> js) & 1).astype(bool)
        ix = np.where(bits if k == d else ~bits)[1].reshape(-1, k)
        passed = np.zeros(len(D), dtype=bool)
        for cols in codes:
            todo = np.flatnonzero(~passed)
            if not len(todo):
                break
            passed[todo] = is_basis(cols[ix[todo]])
        counts["code"] += int(passed.sum())
        # The columns are powers of x modulo p, with x^h=1. Thus the
        # single basis check certifies all shifts. A basis on D gives
        # a b-dimensional kernel projecting bijectively to every B+g.
        D, bits = D[~passed], bits[~passed]
        if not len(D):
            continue
        hosts = ((D[:, None] << js) & (q-1)) | (D[:, None] >> (h-js))
        periods = np.where(hosts[:, 1:] == D[:, None], js[1:], h).min(axis=1)
        pos = np.where(bits)[1].reshape(-1, d)
        # Within host zero, enumerate all 2^d omissions X. The bits of W
        # index DISTINCT hosts containing X, including host zero.
        W = np.zeros((len(D), s), dtype=np.uint32)
        W[:, 0] = (np.uint32(1) << periods) - 1
        for j in range(d):
            at = ((hosts >> pos[:, j, None]) & 1).astype(np.uint32)
            singleton = (at << js).sum(axis=1, dtype=np.uint32)
            W[:, 1<<j:2<<j] = W[:, :1<<j] & singleton[:, None]
        t = pc[W & 65535] + pc[W >> 16]
        hist = np.bincount((t + (h+1)*np.arange(len(D))[:, None]).ravel(),
                           minlength=len(D)*(h+1)).reshape(-1, h+1)
        assert np.all(hist[:, 0] == 0) and np.all(hist.sum(axis=1) == s)
        ts = np.arange(1, h+1)
        p = hist[:, 1:]
        incidences = periods[:, None]*p
        assert not np.any(incidences % ts)
        total = incidences // ts
        plain = np.ones(len(D), dtype=bool)
        direct = np.ones(len(D), dtype=bool)
        live_r = [0]*len(D)
        for r in range(2, h+1):
            # Anchor X has the smallest witness count r in I. Every
            # compatible state lies in the union of its r stars. At
            # witness count r, X itself was counted r times.
            layer_cap = r*p.copy()
            layer_cap[:, r-1] -= (r-1)*(p[:, r-1] != 0)
            layer_cap = np.minimum(layer_cap, total)
            compatible = layer_cap.sum(axis=1)
            Icap = layer_cap[:, r-1:].sum(axis=1)
            exists = p[:, r-1] != 0
            plain &= ~(exists & (Icap > s))
            possible = exists & ((2**b-1)*Icap > q-compatible)
            direct &= ~possible
            for z in np.flatnonzero(possible):
                live_r[z] |= 1 << r
        # r=1 gives |I|<=s and |N|>=q-s. If the ordinary maximum
        # is s and the number of stars <=2^b, extending I by R in a
        # uniformly chosen star gives |I|+|R|/2^b <= s.
        extension = plain & (periods <= 2**b)
        counts["direct"] += int(direct.sum())
        counts["extension_only"] += int((extension & ~direct).sum())
        unresolved = ~(direct | extension)
        counts["left"] += int(unresolved.sum())
        for z in np.flatnonzero(unresolved)[:max(0, 3-len(examples))]:
            examples.append((int(D[z]), [r for r in range(2,h+1) if live_r[z] >> r & 1]))
    assert sum(counts.values()) == len(reps)
    print(h, d, len(reps), *(counts[key] for key in ("code","direct","extension_only","left")),
          examples, flush=True)

print("h d affine_reps cyclic_certificate direct_bound extension_only unresolved first_unresolved_(Dmask,r)")
for h in range(10, 25):
    for d in (9, 10):
        if d < h:
            run(h, d)
```
