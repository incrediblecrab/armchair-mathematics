```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod

def square(v):
    return v >= 0 and isqrt(v)**2 == v

def certificate(N, q, a):
    return [(i, isqrt(a+i*q)) for i in range(N) if square(a+i*q)]

qr64 = {r*r % 64 for r in range(64)}

@lru_cache(None)
def offsets(N, h, qm, am):
    return tuple(j for j in range(h-N+1, N)
                 if j not in (0, h) and (am+j*qm) % 64 in qr64)

def divisors(factors):
    ds = [1]
    for p, e in factors.items():
        old = ds[:]
        for k in range(1, e+1):
            ds.extend(d*p**k for d in old)
    return ds

hf = ({}, {}, {2:1}, {3:1}, {2:2}, {5:1})

def sweep(N, H, factors):
    q = prod(p**e for p, e in factors.items())
    best, witness, anchors, windows = 0, None, 0, 0
    for h in range(1, H+1):
        v = h*q
        if v % 4 == 2:
            continue
        fac = factors.copy()
        for p, e in hf[h].items():
            fac[p] = fac.get(p, 0) + e
        for d in divisors(fac):
            if d*d > v:
                continue
            s = v//d
            if (s-d) % 2:
                continue
            x = (s-d)//2  # d=s includes zero when applicable.
            a0 = x*x
            anchors += 1
            windows += N-h
            hits = [0, h]
            for j in offsets(N, h, q % 64, a0 % 64):
                if square(a0+j*q):
                    hits.append(j)
            if len(hits) <= best:
                continue
            hits.sort()
            left = 0
            for right, j in enumerate(hits):
                if j < h:
                    continue
                start = j-N+1
                while hits[left] < start:
                    left += 1
                if right-left+1 > best:
                    best = right-left+1
                    witness = a0+start*q
    if witness is not None:
        assert len(certificate(N, q, witness)) == best
    return q, best, witness, anchors, windows

primes = (31,37,41,43,47,53,59,61,67,71,73,79)
for N, H, k, allowed in ((57,4,9,primes), (70,5,7,primes[:-1])):
    bench = certificate(N, 24, 1)
    assert (len(bench))*(H+1) > N-1
    print("N, benchmark indices, gap cap:", N, [i for i,r in bench], H, flush=True)
    hist = Counter()
    count = na = nw = 0
    strongest = None
    for ps in combinations(allowed, k):
        q, best, a, anchors, windows = sweep(N, H, dict.fromkeys(ps, 1))
        count += 1
        hist[best] += 1
        na += anchors
        nw += windows
        if strongest is None or best > strongest[0]:
            strongest = (best, ps, q, a, certificate(N, q, a))
        if best > len(bench):
            print("WIN: N, primes, q, a, (index,root):",
                  N, ps, q, a, certificate(N, q, a), flush=True)
    print("steps, anchors, anchor-window incidences, per-step anchored-max histogram:",
          count, na, nw, sorted(hist.items()))
    print("strongest anchored witness (count, primes, q, a, hits):", strongest)
    print("upper bound for any window without an anchor:", 1+(N-1)//(H+1),
          flush=True)
```
