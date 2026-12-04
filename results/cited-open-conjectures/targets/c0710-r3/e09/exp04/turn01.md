```python
from math import gcd, isqrt
from functools import cache
from time import monotonic
import numpy as np
from sympy import factorint

def certificate(q, a):
    out = []
    for i in range(100):
        v = a + i*q
        if v >= 0 and isqrt(v)**2 == v:
            out.append((i, isqrt(v)))
    return out

bench = certificate(24, 1)
assert len(bench) == 16
print("benchmark (index,root):", bench, flush=True)

def iroots(v):
    # The floating estimate is not the test: certify both integer bounds.
    r = np.sqrt(v).astype(np.int64)
    r -= r*r > v
    r += (r+1)*(r+1) <= v
    assert np.all(r*r <= v) and np.all(v < (r+1)*(r+1))
    return r

@cache
def four_ok(n):
    return len(factorint(n)) <= 4

def block_ok(v):
    # Below 3*5*7*11*13 an odd number cannot have five prime factors.
    large = np.unique(v[v >= 15015])
    bad = [int(n) for n in large if not four_ok(int(n))]
    return ~np.isin(v, bad) if bad else np.ones(v.shape, dtype=bool)

# Label the pair with the earlier starting index first, so f >= 0.
# Both pairs fit only if f+e <= 99. Equal starts are included.
ef = np.array([(e, f) for e in range(1, 100) for f in range(100-e)],
              dtype=np.int64)
D = np.repeat(np.arange(1, 100, dtype=np.int64), len(ef))
E, F = np.tile(ef, (99, 1)).T
prod = 4*D*E
offset = np.arange(-99, 100, dtype=np.int64)
cols = np.arange(100)
stats = dict(polynomials=0, positive_rationals=0, linear_rationals=0,
             primitive_factorizations=0, seeds_after_within_s_dedup=0,
             placements_after_within_s_dedup=0)
bands = [(1, 1000), (1000, 10**6), (10**6, 10**9), (10**9, 2**63)]
best = [None]*len(bands)
qmax = 0
bench_seen = False
start = monotonic()

def reconstruct(n, m, d, e, f, s, rows, linear=False):
    # t=n/m; normalize sign, then enforce x,z>0 before factoring s.
    n = np.where(m < 0, -n, n)
    m = np.abs(m)
    ok = (m > 0) & (n > 0) & (2*d*m > s*n) & (2*e*n > s*m)
    n,m,d,e,f = (v[ok] for v in (n,m,d,e,f))
    stats["positive_rationals"] += len(n)
    if linear:
        stats["linear_rationals"] += len(n)
    if not len(n):
        return
    for k in range(1, s+1):
        if s % k:
            continue
        l = s//k
        u, v = l*n, k*m
        g = np.gcd(u, v)
        A, B = u//g, v//g
        X, Z = 2*B*d, 2*A*e
        ok = ((A & B & 1) == 1) & (X % k == 0) & (Z % l == 0)
        x, z = X//k-k*A, Z//l-l*B
        q = 8*A*B
        ok &= (x > 0) & (z > 0) & (np.gcd(x,q) == 1)
        if not ok.any():
            continue
        A,B,x,z,q,dd,ee,ff = (w[ok] for w in (A,B,x,z,q,d,e,f))
        keep = block_ok(A) & block_ok(B)
        A,B,x,z,q,dd,ee,ff = (w[keep] for w in (A,B,x,z,q,dd,ee,ff))
        if not len(q):
            continue
        assert int(max((x+2*k*A).max(), (z+2*l*B).max()))**2 < 2**63
        assert 99*int(q.max()) < 2**63
        assert np.all(z*z-x*x == ff*q)
        assert np.all((x+2*k*A)**2-x*x == dd*q)
        assert np.all((z+2*l*B)**2-z*z == ee*q)
        stats["primitive_factorizations"] += len(q)
        rows.append(np.column_stack((q,x,dd)))

for s in range(1, 198):
    mask = prod > s*s
    d,e,f = D[mask], E[mask], F[mask]
    stats["polynomials"] += len(d)
    # a2*t^2 + 2*h*t + c = 0
    a2, h, c = 4*e*e-s*s, 2*s*(d-e-2*f), s*s-4*d*d
    disc = h*h-a2*c
    r = iroots(np.maximum(disc, 0))
    sq = (a2 != 0) & (r*r == disc)
    rows = []
    for sign in (1, -1):
        ok = sq if sign == 1 else sq & (r != 0)
        reconstruct(-h[ok]+sign*r[ok], a2[ok], d[ok], e[ok], f[ok], s, rows)
    ok = (a2 == 0) & (h != 0)
    assert not np.any((a2 == 0) & (h == 0) & (c == 0))
    reconstruct(-c[ok], 2*h[ok], d[ok], e[ok], f[ok], s, rows, linear=True)

    if rows:
        t = np.concatenate(rows)
        t = t[np.lexsort((t[:,2], t[:,1], t[:,0]))]
        # For identical q,x, the smallest d includes all other placements.
        t = t[np.r_[True, np.any(t[1:,:2] != t[:-1,:2], axis=1)]]
        stats["seeds_after_within_s_dedup"] += len(t)
        stats["placements_after_within_s_dedup"] += int(np.sum(100-t[:,2]))
        qmax = max(qmax, int(t[:,0].max()))
        for j in range(0, len(t), 1024):
            q,x,dd = t[j:j+1024].T
            assert int(x.max())**2 + 99*int(q.max()) < (2**31-1)**2
            vals = (x*x)[:,None] + q[:,None]*offset
            rr = iroots(np.maximum(vals, 0))
            hits = rr*rr == vals
            cs = np.zeros((len(q), 200), dtype=np.int16)
            np.cumsum(hits, axis=1, dtype=np.int16, out=cs[:,1:])
            # Column c starts at x^2+(c-99)q; c>=d iff both first-pair hits fit.
            counts = np.where(cols >= dd[:,None], cs[:,100:]-cs[:,:-100], 0)
            peak = counts.max(axis=1)
            for i in np.flatnonzero(q == 24):
                shift, rem = divmod(int(x[i])**2-1, 24)
                if rem == 0 and 0 <= shift <= 99-int(dd[i]):
                    assert counts[i,99-shift] == 16
                    bench_seen = True
            for b,(lo,hi) in enumerate(bands):
                ix = np.flatnonzero((q >= lo) & (q < hi))
                if not len(ix):
                    continue
                i = ix[peak[ix].argmax()]
                score = int(peak[i])
                if best[b] is None or score > best[b][0]:
                    col = int(counts[i].argmax())
                    qq = int(q[i])
                    aa = int(x[i])**2 + (col-99)*qq
                    cert = certificate(qq, aa)
                    assert len(cert) == score and gcd(qq,aa) == 1
                    best[b] = (score, qq, aa)
                    if score > len(bench):
                        print("COUNTEREXAMPLE N,q,a:", 100, qq, aa,
                              "indexed roots:", cert, flush=True)
                        raise SystemExit
    if s % 40 == 0 or s == 197:
        print("through s =", s, stats, "max q =", qmax,
              "band best (count,q,a) =", best,
              "seconds =", round(monotonic()-start,1), flush=True)

assert bench_seen
print("COMPLETE; benchmark recovered; bands:", bands, "best:", best)
```
