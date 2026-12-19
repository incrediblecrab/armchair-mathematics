```python
from bisect import bisect_left, bisect_right
from math import gcd, isqrt

LIMIT = 1 << 128
DEGREES = range(4, 17)
DEFECT_CUTS = (1, 2, 4, 16, 64, 256, 1024, 10_000, 1_000_000)

def iroot(n, s):
    x = 1 << ((n.bit_length() + s - 1) // s)
    while True:
        y = ((s - 1) * x + n // x**(s - 1)) // s
        if y >= x:
            return x
        x = y

def rows():
    # r=1 is a sentinel: emit h=0 just once, independently of r.
    third = [(1, 0, 1)]
    for r in range(5, 128):
        if any(r % t == 0 for t in range(2, isqrt(r) + 1)):
            continue
        h, rh = 1, r
        while rh <= LIMIT:
            third.append((r, h, rh))
            h, rh = h + 1, rh * r
    for r, h, rh in third:
        j, odd = 0, rh
        while odd <= LIMIT:
            yield r, h, j, odd, (LIMIT // odd).bit_length() - 1
            j, odd = j + 1, odd * 3

def record(n, den, s, r, h, j, i, U, p, q, k, d, P):
    g = gcd(n, den)
    return (n // g, den // g, (s, r, h, j, i, U, p, q, k, d, P))

def certificate(rec):
    n, den, (s, r, h, j, i, U, p, q, k, d, P) = rec
    assert U == (1 << i) * 3**j * r**h == k * q**s
    assert d == p**s - U and P == abs(d) * p * k * q
    assert gcd(p, U) == 1 and q > 1 and k > 1
    assert min(p**s, U)**2 * den == P**3 * n
    L, T, R = (2*p*q - 1)**s, k*(2*q*q)**s, (2*p*q + 1)**s
    return dict(ratio=f"{n}/{den}", s=s, r=r, h=h, j=j, i=i, U=U,
                p=p, q=q, k=k, d=d, P=P, legendre=(L < T < R))

def scan():
    blocks = list(rows())
    print("distinct U including 1:", sum(imax + 1 for *_, imax in blocks))
    zero = (0, 1, None)
    overall = zero
    bands = [zero] * (len(DEFECT_CUTS) + 1)
    pairs_total = tested_total = hits_total = 0
    for s in DEGREES:
        powers = ([p**s for p in range(iroot(LIMIT, s) + 2)]
                  if s >= 7 else None)
        best = zero
        pairs = tested = hits = 0
        for r, h, j, odd, imax in blocks:
            oq = 3**(j // s) * r**(h // s)
            ok = 3**(j % s) * r**(h % s)
            for i in range(s if oq == 1 else 0, imax + 1):
                a, b = divmod(i, s)
                k = ok << b
                if k == 1:
                    continue
                q, U = oq << a, odd << i
                pairs += 1
                if powers is not None:
                    lo = bisect_right(powers, U) - 1
                elif s == 4:
                    lo = isqrt(isqrt(U))
                else:
                    lo = iroot(U, s)
                for p in (lo, lo + 1):
                    if gcd(p, U) != 1:
                        continue
                    tested += 1
                    v = powers[p] if powers is not None else p**s
                    d = v - U
                    P = abs(d) * p * k * q
                    n, den = min(v, U)**2, P**3
                    if n > den:
                        hits += 1
                        if hits <= 3:
                            rec = record(n, den, s, r, h, j, i, U, p, q, k, d, P)
                            print("HIT:", certificate(rec), "powered L,T,R:",
                                  (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s)
                    band = bisect_left(DEFECT_CUTS, abs(d))
                    old = bands[band]
                    if n * old[1] > den * old[0]:
                        bands[band] = record(n, den, s, r, h, j, i, U, p, q, k, d, P)
                    if n * best[1] > den * best[0]:
                        best = record(n, den, s, r, h, j, i, U, p, q, k, d, P)
        if best[0] * overall[1] > overall[0] * best[1]:
            overall = best
        pairs_total += pairs
        tested_total += tested
        hits_total += hits
        print("degree", s, "eligible (U,s)", pairs, "tested p", tested,
              "hits", hits, "best", certificate(best), flush=True)
    print("TOTAL eligible pairs, tested numerators, strict hits:",
          pairs_total, tested_total, hits_total)
    print("OVERALL:", certificate(overall))
    # No numerical limits for the “first two search boxes” were supplied.
    # Give exact maxima beyond explicit defect cutoffs without assuming their limits.
    for t, cutoff in enumerate(DEFECT_CUTS):
        best = zero
        for rec in bands[t+1:]:
            if rec[0] * best[1] > best[0] * rec[1]:
                best = rec
        if best[0]:
            print("|d| >", cutoff, "best:", certificate(best))

scan()
```
