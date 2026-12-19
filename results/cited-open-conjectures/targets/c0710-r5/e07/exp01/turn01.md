```python
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd, isqrt

def square_hits(a, q, first, last):
    hits = []
    for n in range(first, last + 1):
        v = a + n*q
        if v >= 0:
            r = isqrt(v)
            if r*r == v:
                hits.append((n, r))
    return hits

benchmark = square_hits(1, 24, 0, 56)
print("benchmark:", benchmark, flush=True)
assert len(benchmark) == 12

# P <= kj-li < 18*l; in the special family R <= P as well.
bound = 18 * isqrt(18*10000)
base = [0] * (bound + 1)
sieve = bytearray([1]) * (bound + 1)
for p in range(2, bound + 1):
    if sieve[p]:
        for m in range(2*p, bound + 1, p):
            sieve[m] = 0
        m = p
        while m <= bound:
            base[m] = p
            m *= p

def search(B, special):
    counts, hist = Counter(), Counter()
    best = None
    moduli = set()
    for j in range(2, 19):
        L = isqrt(B*j)
        counts["tuples_with_local_l_bound"] += (j-1)*L*(L-1)//2
        for i in range(1, j):
            for l in range(2, L+1):
                # kj-li > 0 and i*l^2-j*k^2 > 0 are necessary
                # for P/C > 0 and x > 0, respectively.
                kmin = i*l//j + 1
                kmax = isqrt((i*l*l-1)//j)
                for k in range(kmin, kmax+1):
                    num, den = k*j-l*i, k*l*(l-k)
                    if den > B*num:
                        continue
                    d = gcd(num, den)
                    P, C = num//d, den//d
                    q = P*C
                    if q <= 10**6 or base[P] <= 2:
                        continue
                    if special:
                        R, rem = divmod(C, 120)
                        if rem or R > P or base[R] <= 5 or base[R] == base[P]:
                            continue
                    counts["factor_tuples"] += 1
                    x, rem = divmod(C*i-k*k*P, 2*k)
                    if rem or x <= 0 or gcd(x, q) != 1:
                        continue
                    assert (x+k*P)**2 == x*x+i*q and (x+l*P)**2 == x*x+j*q
                    counts["primitive_integral_triples"] += 1
                    moduli.add(q)
                    lo = j-56
                    pairs = square_hits(x*x, q, lo, 56)
                    offsets = [t for t, r in pairs]
                    assert all(t in offsets for t in (0, i, j))
                    peak, start = 0, None
                    for s in range(lo, 1):
                        h = bisect_right(offsets, s+56) - bisect_left(offsets, s)
                        if h > peak:
                            peak, start = h, s
                        if h > len(benchmark):
                            counts["winning_window_incidences"] += 1
                    counts["window_incidences"] += 57-j
                    hist[peak] += 1
                    a = x*x+start*q
                    key = (-peak, q, a)
                    if best is None or key < best[0]:
                        certificate = square_hits(a, q, 0, 56)
                        assert len(certificate) == peak
                        best = (key, dict(a=a, q=q, N=57, P=P, C=C, x=x,
                                          i=i, j=j, k=k, l=l, s=start,
                                          hits=certificate))
    print("family:", "C=120R, R<=P" if special else "all C<=10000P",
          "\ncounts:", dict(counts), "\ndistinct reconstructed moduli:", len(moduli),
          "\ntriple histogram by best window:", sorted(hist.items()),
          "\nwinning window incidences:", counts["winning_window_incidences"],
          "\nbest reconstructed window:", best[1] if best else None, flush=True)

search(120, True)
search(10000, False)
```
