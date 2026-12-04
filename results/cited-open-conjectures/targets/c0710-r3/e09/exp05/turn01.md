```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

U = (0, 1, 3, 11, 22, 25, 32, 36, 41, 42, 48, 49, 55)
P = (5, 7, 11, 13, 17)
for p in P:
    squares = {x*x % p for x in range(p)}
    assert not any(all((a+i*q) % p in squares for i in U)
                   for q in range(1, p) for a in range(p))
print("Verified forced divisors of q, allowing zero residues:", P)

def hits(a, q, indices):
    out = []
    for i in indices:
        n = a+i*q
        x = isqrt(n)
        if x*x == n:
            out.append((i, x))
    return out

bench = hits(1, 24, range(57))
print("Benchmark at N=57:", bench)

# Allowed residues for u/e and h/e^2 at forced primes not dividing e.
ur, hr = {}, {}
for p in P:
    ur[p] = {0, pow(2, -1, p), pow(3, -1, p)}
    hr[p] = set()
    for w in ur[p]:
        f = 6*w*w-6*w+1
        b = 18*w*w+48*w-107
        hr[p].update((s*3*f-b) % p for s in (-1, 1))

def sieve(e, L, large):
    if large:
        # h=3*root-B is even and is -e^2 modulo 3.
        m, r = 6, np.array([(-4*e*e) % 6], dtype=np.int64)
    else:
        m, r = 1, np.array([0], dtype=np.int64)
    for p in P:
        if e % p == 0:
            continue
        residues = hr[p] if large else ur[p]
        scale = e*e if large else e
        t = np.array([(scale*z) % p for z in residues], dtype=np.int64)
        lifts = ((t[:, None]-r)*pow(m, -1, p)) % p
        r = (r+m*lifts).ravel()
        m *= p
    for z in r[r <= L].tolist():
        yield from range(z or m, L+1, m)

tot = Counter()
by_band = [Counter() for _ in range(4)]
hist = Counter()
examples = {}
wins = []

def record(e, u, a, q, branch, counts):
    uh = hits(a, q, U)
    assert {0, 1, 3, 11} <= {i for i, x in uh}
    counts[branch+"_four"] += 1
    hist[branch, len(uh)] += 1
    full = hits(a, q, range(57))
    examples.setdefault((branch, len(uh)), (e, u, a, q, uh, full))
    if len(full) > len(bench):
        wins.append((e, u, a, q, full))

for e in range(1, 1025):
    counts = Counter()
    e2, e3, e4 = e**2, e**3, e**4
    L = 1+isqrt(294*e3-1)
    for u in sieve(e, L, False):
        v = 3*u-e
        F = v*v-3*u*u
        if v <= u or F <= 0 or gcd(u, e) != 1:
            continue
        counts["direct_u"] += 1
        a, q = F*F, 4*e*u*v*(v-u)
        n = a+11*q
        if isqrt(n)**2 == n:
            record(e, u, a, q, "direct", counts)

    for h in sieve(e, L, True):
        counts["sieved_h"] += 1
        # 36h*u^2 - b*u + c = 0.
        b = 10560*e3-96*e*h
        c = h*h-214*e2*h+11440*e4
        D = b*b-144*h*c
        if D < 0:
            continue
        d = isqrt(D)
        if d*d != D:
            continue
        counts["square_D"] += 1
        for num in ({b+d, b-d} if d else (b,)):
            u, rem = divmod(num, 72*h)
            if rem or u <= L or gcd(u, e) != 1:
                continue
            v = 3*u-e
            F = v*v-3*u*u
            a, q = F*F, 4*e*u*v*(v-u)
            if v <= u or F <= 0 or any(q % p for p in P):
                continue
            B = 18*u*u+48*e*u-107*e2
            n = a+11*q
            assert (B+h)**2 == 9*n and isqrt(n)**2 == n
            record(e, u, a, q, "large", counts)
    tot.update(counts)
    by_band[(e-1)//256].update(counts)

print("Counts by consecutive bands of 256 defects:", list(map(dict, by_band)))
print("Totals:", dict(tot))
print("U-hit histogram among four-hit reconstructions:", dict(sorted(hist.items())))
for k in sorted(examples):
    print("Example (branch,U count); (e,u,a,q,U roots,all 57 roots):", k, examples[k])
print("Number beating benchmark:", len(wins), "first certificates:", wins[:3])
```
