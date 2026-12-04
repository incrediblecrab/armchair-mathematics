```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

LIMIT = 100_000_000
STEP = 2_500_000

def square(n):
    return n >= 0 and isqrt(n)**2 == n

benchmark = [(i, isqrt(1 + 24*i)) for i in range(57) if square(1 + 24*i)]
print("57-term benchmark (index, root):", benchmark, flush=True)

# For an eligible c, gcd(c,22)=1. Thus gcd(c,q)=1 forces both
# deviations 2q and 11q to be coprime to c. Neither representation
# can have a common factor in its two coordinates.
#
# Gaussian factorization gives each such unordered representation once:
# u+iv is, up to signs and interchange, (1+i)(m+in)^2,
# m>n>0 coprime of opposite parity. Then c=m²+n² and
# d=c²-u²=4mn(m²-n²), with u the smaller absolute coordinate.
# Conversely these c have only primes 1 mod 4, and every supported
# c>1 occurs. The omitted c=1 has no positive deviation.
hist = Counter()
total = Counter()
decade = Counter()
windows = Counter()

def inspect_match(c, d, e):
    assert d % 2 == 0 and 11*d == 2*e
    q = d // 2
    assert gcd(c, q) == 1
    a = c*c - 16*q
    forced = [(i, isqrt(a+i*q)) for i in (5, 14, 16, 18, 27)]
    assert all(r*r == a+i*q for i, r in forced)
    if q <= 1_000_000:
        print("primitive match below cutoff:", (c, q, a), "forced:", forced)
        return
    hits = {i: isqrt(a+i*q) for i in range(-29, 62) if square(a+i*q)}
    counts = {s: sum(s <= i < s+57 for i in hits) for s in range(-29, 6)}
    windows.update(counts.values())
    best = max(counts.values())
    shifts = [s for s in counts if counts[s] == best]
    s = shifts[0]
    cert = [(i-s, r) for i, r in hits.items() if s <= i < s+57]
    print("eligible match:", (c, q, a), "best:", best, "best shifts:", shifts,
          "first best start:", a+s*q, "(window index, root):", cert, flush=True)

for L in range(1, LIMIT+1, STEP):
    H = min(L+STEP-1, LIMIT)
    cc, dd = [], []
    for m in range(isqrt(L//2)+1, isqrt(H-1)+1):
        mm = m*m
        lo = 1 if L <= mm else isqrt(L-mm-1)+1
        lo += (lo % 2 == m % 2)
        hi = min(m-1, isqrt(H-mm))
        if lo > hi:
            continue
        n = np.arange(lo, hi+1, 2, dtype=np.int64)
        n = n[np.gcd(m, n) == 1]
        if n.size:
            nn = n*n
            cc.append((mm+nn).astype(np.int32))
            dd.append(4*m*n*(mm-nn))
    c0, d0 = np.concatenate(cc), np.concatenate(dd)
    order = np.argsort(c0, kind="stable")
    cs, ds = c0[order], d0[order]
    del cc, dd, order, c0, d0

    if L == 1:
        for c in range(1, 1000, 2):
            brute = {c*c-u*u for u in range(1, c) if gcd(c,u) == 1
                     and square(2*c*c-u*u)}
            i, j = np.searchsorted(cs, [c, c+1])
            assert sorted(brute) == sorted(ds[i:j].tolist()), c
        print("Primitive deviation lists verified directly for odd c < 1000.")

    starts = np.r_[0, np.flatnonzero(cs[1:] != cs[:-1])+1]
    sizes = np.diff(np.r_[starts, cs.size])
    stats = Counter(centers=int(starts.size), deviations=int(ds.size))
    for k0, freq0 in zip(*np.unique(sizes, return_counts=True)):
        k, freq = int(k0), int(freq0)
        assert k & (k-1) == 0
        hist[k] += freq
        if k == 1:
            continue
        stats["centers_with_two_or_more"] += freq
        stats["unordered_pairs"] += freq*k*(k-1)//2
        ix = starts[sizes == k]
        rows = np.sort(ds[ix[:, None] + np.arange(k)], axis=1)
        for gap in range(1, k):
            rr, jj = np.nonzero(11*rows[:, :-gap] == 2*rows[:, gap:])
            for r, j in zip(rr, jj):
                c, d, e = int(cs[ix[r]]), int(rows[r, j]), int(rows[r, j+gap])
                stats["primitive_matches"] += 1
                stats["eligible_matches"] += (d//2 > 1_000_000)
                inspect_match(c, d, e)
    total.update(stats)
    decade.update(stats)
    if H % 10_000_000 == 0:
        print("interval", H-9_999_999, H, dict(decade), flush=True)
        decade.clear()

print("TOTAL:", dict(total))
print("Primitive deviations per center -> number of centers:", sorted(hist.items()))
print("Eligible windows by exact hit count:", sorted(windows.items()))
```
