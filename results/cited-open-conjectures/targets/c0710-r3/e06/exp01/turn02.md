```python
from math import gcd, isqrt
from collections import Counter
import numpy as np
from sympy import primerange

M, N, target, cut = 120120, 57, 13, 116400000
D = N - 1
bench = [(i, isqrt(1 + 24*i)) for i in range(N)
         if isqrt(1 + 24*i)**2 == 1 + 24*i]
assert len(bench) == target - 1
print("benchmark:", bench, flush=True)

# For x < x+2kP at index gap d, k(x+kP)=Md/4. Thus k^2 P < MD/4.
limit = M*D//4 - 1
omega = np.zeros(limit+1, dtype=np.uint8)
for p in primerange(2, limit+1):
    omega[int(p)::int(p)] += 1
unit = np.ones(limit+1, dtype=bool)
for p in (2, 3, 5, 7, 11, 13):
    unit[::p] = False
assert 8*3*5*7*11*13 == M
assert (M*D//4)**2 + D*M*limit < 2**44  # all array arithmetic fits int64

def exact_window(P, x, d):
    q = M*P
    lo = d-D
    hits = []
    for j in range(lo, D+1):
        z = x*x+j*q
        if z >= 0 and (r := isqrt(z))**2 == z:
            hits.append((j, r))
    assert (0, x) in hits and any(j == d for j, r in hits)
    count, start = max((sum(s <= j <= s+D for j, r in hits), s)
                       for s, _ in hits if s <= 0)
    a = x*x+start*q
    cert = [(j-start, r) for j, r in hits if start <= j <= start+D]
    assert len(cert) == count and all(0 <= j < N and r*r == a+j*q for j, r in cert)
    return len(hits), count, (N, a, q, P, cert)

for high in (True, False):
    for w in (2, 3):
        pool = np.flatnonzero(unit & (omega == w)).astype(np.int64)
        pool = pool[(M*pool > cut) == high]
        print("above_cut:", high, "omega:", w, "bounded cofactors:", len(pool), flush=True)
        if not len(pool):
            continue
        seen = np.zeros(limit+1, dtype=bool)
        pairs = winning_pairs = 0
        hist = Counter()
        best, witness = -1, None
        for d in range(1, D+1):
            C = M*d//4
            for k in range(1, isqrt((C-1)//int(pool[0]))+1):
                u, rem = divmod(C, k)
                if rem:
                    continue
                end = int(np.searchsorted(pool, (u-1)//k, side="right"))
                for b in range(0, end, 16384):
                    P = pool[b:min(b+16384, end)]
                    x = u-k*P
                    q = M*P
                    good = np.gcd(x, q) == 1
                    P, x, q = P[good], x[good], q[good]
                    if not len(P):
                        continue
                    assert np.all((x+2*k*P)**2 == x*x+d*q)
                    seen[P] = True
                    pairs += len(P)
                    # All windows containing this pair are subsets of [d-D,D].
                    # Score the union first; resolve individual windows whenever
                    # the union could improve the record or contain a win.
                    scores = np.full(len(P), 2, dtype=np.uint8)
                    xx = x*x
                    for j in range(d-D, D+1):
                        if j == 0 or j == d:
                            continue
                        z = xx+j*q
                        t = np.maximum(z, 0)
                        r = np.sqrt(t).astype(np.int64)
                        rr = r*r
                        assert np.all((rr <= t) & (t < rr+2*r+1))
                        scores += rr == z
                    bc = np.bincount(scores)
                    for h in np.flatnonzero(bc):
                        hist[int(h)] += int(bc[h])
                    for h in range(len(bc)-1, 1, -1):
                        if h <= best and h < target:
                            break
                        for i in np.flatnonzero(scores == h):
                            total, count, cert = exact_window(int(P[i]), int(x[i]), d)
                            assert total == h
                            if count >= target:
                                winning_pairs += 1
                                if winning_pairs == 1:
                                    print("WIN (N,a,q,P,index-root pairs):", cert, flush=True)
                            if count > best:
                                best, witness = count, cert
                            if h <= best and h < target:
                                break
        assert sum(hist.values()) == pairs
        print("above_cut:", high, "omega:", w, "distinct P with pair:", int(seen.sum()),
              "primitive pairs:", pairs, "union-hit histogram:", sorted(hist.items()),
              "winning pairs:", winning_pairs, "maximum in pair-containing window:", best,
              "witness (N,a,q,P,index-root pairs):", witness, flush=True)
```
