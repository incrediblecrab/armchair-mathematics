```python
from math import gcd, isqrt
from functools import lru_cache
from bisect import bisect_right
from sympy import divisors, factorint

M = 120120
cut = 116400000

@lru_cache(None)
def prime_power(P):
    return P > 1 and gcd(M, P) == 1 and len(factorint(P)) == 1

for N, target, gap_bound in [(57, 13, 18), (210, 24, 41)]:
    benchmark = [i for i in range(N) if isqrt(1 + 24*i)**2 == 1 + 24*i]
    print("N, benchmark count, indices:", N, len(benchmark), benchmark, flush=True)
    assert len(benchmark) + 1 == target
    # Differences of two primitive roots are even, so k and l are even.
    divs = {d: [(int(k), M*d//int(k)) for k in divisors(M*d) if k % 2 == 0]
            for d in range(1, gap_bound)}
    triples = []
    for d in range(1, gap_bound):
        for e in range(1, gap_bound-d+1):
            for k, u in divs[d]:
                for l, v in divs[e]:
                    if v <= u:
                        continue
                    P, rem = divmod(v-u, k+l)
                    if rem or k*P >= u or (u-k*P) % 2 or not prime_power(P):
                        continue
                    x = (u-k*P)//2
                    q = M*P
                    if gcd(x, q) != 1:
                        continue
                    assert (x+k*P)**2 == x*x+d*q
                    assert (x+(k+l)*P)**2 == x*x+(d+e)*q
                    triples.append((P, x, d, e))
    print("reconstructed triples:", len(triples), flush=True)
    for high in (True, False):
        batch = [t for t in triples if (M*t[0] > cut) == high]
        best = -1
        witness = None
        winning_triples = 0
        for P, x, d, e in batch:
            q = M*P
            lo = d+e-(N-1)
            hits = []
            for j in range(lo, N):
                z = x*x+j*q
                if z >= 0 and isqrt(z)**2 == z:
                    hits.append(j)
            # Moving a window start to its first hit loses nothing and never
            # moves it past 0, since the window must contain the anchor at 0.
            local = 0
            start = None
            for h, s in enumerate(hits):
                if s > 0:
                    break
                count = bisect_right(hits, s+N-1)-h
                if count > local:
                    local, start = count, s
            winning_triples += local >= target
            if local > best:
                a = x*x+start*q
                cert = [(j, isqrt(a+j*q)) for j in range(N)
                        if a+j*q >= 0 and isqrt(a+j*q)**2 == a+j*q]
                assert len(cert) == local and all(r*r == a+j*q for j, r in cert)
                best, witness = local, (N, a, q, P, cert)
        print("above_cut:", high, "triples:", len(batch),
              "distinct P:", len({t[0] for t in batch}),
              "winning triples:", winning_triples, "maximum:", best,
              "witness (N,a,q,P,index-root pairs):", witness, flush=True)
```
