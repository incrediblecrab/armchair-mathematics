```python
from math import gcd, isqrt, prod
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import factorint

start = monotonic()
min_q = 8 * prod((3, 5, 7, 11, 13, 17, 19, 23, 29))
benchmark = [i for i in range(100) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("benchmark", len(benchmark), benchmark, "minimum family q", min_q, flush=True)

def floor_root(v):
    # Floating point supplies only a guess; integer inequalities certify every result.
    r = np.sqrt(v).astype(np.int64)
    sq = r*r
    if np.any(sq > v):
        r -= sq > v
        sq = r*r
    assert np.all(sq <= v) and np.all(v - sq <= 2*r)
    return r, sq

# Interchanging the pairs replaces R by 1/R. Enumerate the earlier start
# first, breaking ties by gap; allow either sum or difference for both pairs.
D0, E0, F0 = np.ogrid[1:100, 1:100, 0:100]
d, e, f = np.nonzero((E0 + F0 <= 99) & ((F0 != 0) | (D0 <= E0)))
d += 1
e += 1
T = d - e - 2*f
span = np.maximum(d, f + e)
E4, D4 = 4*e*e, 4*d*d
offsets = np.arange(-99, 100, dtype=np.int64)
columns = np.arange(100)
stats = dict(polynomials=0, identities=0, positive_roots=0, linear_roots=0,
             placements=0, max_reconstructed_q=0, family_roots=0,
             family_placements=0)
best = {"all": (-1, None), "family": (-1, None)}
family_qs = set()

@lru_cache(None)
def nine_odd(P):
    return len(factorint(P)) == 9

for s in range(1, 397):
    A, C, H = E4 - s*s, s*s - D4, 2*s*T
    disc = H*H - A*C
    root, square = floor_root(np.maximum(disc, 0))
    good = (A != 0) & (disc == square)
    ident = (A == 0) & (H == 0) & (C == 0)
    assert np.all((d[ident] == e[ident]) & (f[ident] == 0) & (2*d[ident] == s))
    stats["polynomials"] += len(d)
    stats["identities"] += int(ident.sum())
    chunks = []

    def add(ix, num, den, linear=False):
        # num/den = t = sR/2.
        pos = (num != 0) & ((num > 0) == (den > 0))
        ix, num, den = ix[pos], np.abs(num[pos]), np.abs(den[pos])
        if not len(ix):
            return
        g = np.gcd(num, den)
        m, n = num//g, den//g
        q = 4*m*n
        x = np.abs(d[ix]*n - m)
        L = span[ix]
        assert int(x.max())**2 + 99*int(q.max()) < 2**62
        for j in (f[ix], f[ix] + e[ix]):
            v = x*x + j*q
            assert np.all(floor_root(v)[1] == v)
        stats["positive_roots"] += len(ix)
        stats["linear_roots"] += len(ix) if linear else 0
        stats["placements"] += int((100-L).sum())
        stats["max_reconstructed_q"] = max(stats["max_reconstructed_q"], int(q.max()))

        fam = np.zeros(len(ix), dtype=bool)
        k = np.flatnonzero((q >= min_q) & (q % 8 == 0))
        if k.size:
            common = np.gcd(x[k]*x[k], q[k])
            qr = q[k]//common
            cr = (x[k]*x[k])//common
            possible = (qr >= min_q) & (qr % 16 == 8) & (floor_root(cr)[1] == cr)
            for j in np.flatnonzero(possible):
                primitive_q = int(qr[j])
                if nine_odd(primitive_q//8):
                    fam[k[j]] = True
                    family_qs.add(primitive_q)
        stats["family_roots"] += int(fam.sum())
        stats["family_placements"] += int((100-L[fam]).sum())
        chunks.append((q, x, L, fam))

    ix = np.flatnonzero(good)
    add(ix, s*(-H[ix] + root[ix]), 2*A[ix])
    ix = np.flatnonzero(good & (root != 0))
    add(ix, s*(-H[ix] - root[ix]), 2*A[ix])
    ix = np.flatnonzero((A == 0) & (H != 0))
    add(ix, -C[ix], 8*T[ix], linear=True)

    if chunks:
        q, x, L, fam = [np.concatenate(t) for t in zip(*chunks)]
        # For identical (q,x) the placement intervals are nested: keep the union.
        order = np.lexsort((L, x, q))
        keep = order[np.r_[True, (np.diff(q[order]) != 0) | (np.diff(x[order]) != 0)]]
        for lo in range(0, len(keep), 384):
            k = keep[lo:lo+384]
            v = (x[k]*x[k])[:, None] + q[k, None]*offsets
            hit = floor_root(np.maximum(v, 0))[1] == v
            cs = np.cumsum(hit, axis=1, dtype=np.int16)
            counts = cs[:, 99:].copy()
            counts[:, 1:] -= cs[:, :99]
            counts[columns < L[k, None]] = -1
            for label in ("all", "family"):
                if label == "family":
                    if not np.any(fam[k]):
                        continue
                    counts[~fam[k], :] = -1
                val = int(counts.max())
                if val > best[label][0]:
                    row, col = np.unravel_index(counts.argmax(), counts.shape)
                    h = k[row]
                    qq = int(q[h])
                    aa = int(x[h])**2 + (int(col)-99)*qq
                    if label == "family":
                        g = gcd(aa, qq)
                        aa, qq = aa//g, qq//g
                    hits = [j for j in range(100) if aa+j*qq >= 0
                            and isqrt(aa+j*qq)**2 == aa+j*qq]
                    assert len(hits) == val
                    best[label] = (val, (aa, qq, hits))
    if s % 50 == 0:
        print("through s", s, "elapsed", round(monotonic()-start, 1),
              "maxima", best["all"][0], best["family"][0], flush=True)

print("FINAL", stats)
print("family q count", len(family_qs), "first ten", sorted(family_qs)[:10])
print("exact maxima and witnesses", best)
```
