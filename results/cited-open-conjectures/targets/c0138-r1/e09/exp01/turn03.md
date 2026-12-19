```python
from math import gcd, isqrt
import numpy as np
from sympy import integer_nthroot

Q, K, H = 100000, 1000001, 2928
C = (K-1)**3 * K**5
assert H**15*C < Q**20 <= (H+1)**15*C
assert (K-15**5)*10001**5 > H
assert 317**2 > Q and 317**3 > isqrt(Q**3-1)

prime = bytearray(b"\1")*(Q+1)
prime[:2] = b"\0\0"
for j in range(2, isqrt(Q)+1):
    if prime[j]:
        prime[j*j::j] = bytes((Q-j*j)//j+1)

# Every multiple q of a remaining prime ell has q/ell < ell.
# Thus ell itself is the largest exact prime power of q, with exponent one.
stats = [[0]*7 for _ in range(9)]
samples = []
nblocks = nden = nclasses = nbounded = nell5 = 0

def scan_block(ell):
    qs = range(((10001+ell-1)//ell)*ell, Q+1, ell)
    lo, hi = 15*qs[0]+1, isqrt(qs[-1]**3-1)
    l2, l5 = ell**2, ell**5
    third = l2 <= hi
    m = l2*ell if third else l2
    assert hi < m <= l5

    xs = np.arange(1, ell, dtype=np.int64)
    sq = xs*xs % ell
    residues = ((sq*sq % ell)*xs) % ell  # All products < 10^10.
    keep = residues <= H
    pairs = []
    classes = bounded = 0
    for x, a in zip(xs[keep].tolist(), residues[keep].tolist()):
        inv = pow(5*x**4 % ell, -1, ell)
        u = (a-x**5)//ell
        classes += 1+(H-a)//ell
        for j, D in enumerate(range(a, H+1, ell)):
            r = x + ell*(((u+j)*inv) % ell)
            if third:
                r += l2*((((D-r**5)//l2)*inv) % ell)
            # Reflection gives every root for -D. Since hi < m,
            # each signed class contains at most one bounded p.
            if lo <= r <= hi:
                bounded += 1
                if (r**5-D) % l5 == 0:
                    pairs.append((r, D))
            p = m-r
            if lo <= p <= hi:
                bounded += 1
                if (p**5+D) % l5 == 0:
                    pairs.append((p, -D))

    for q in qs:
        row = stats[(q-10001)//10000]
        row[0] += 1
        t, q5 = q//ell, q**5
        for p, d in pairs:
            if not (15*q < p and p*p < q**3):
                continue
            row[1] += 1
            A = p**5
            if (A-d) % (t*t):
                continue
            row[2] += 1
            k, rem = divmod(A-d, q5)
            if rem:
                continue
            row[3] += 1
            if len(samples) < 12:
                samples.append((ell, p, q, k, d))
            if k < K:
                continue
            row[4] += 1
            if gcd(p, k*q) != 1 or integer_nthroot(k, 5)[1]:
                continue
            row[5] += 1
            M, P = min(A, k*q5), abs(d)*p*k*q
            if M*M > P**3:
                row[6] += 1
                print("WITNESS (p,q,k,s,d,M,P,M^2-P^3):",
                      (p,q,k,5,d,M,P,M*M-P**3), flush=True)
    return len(qs), classes, bounded, len(pairs)

start = 317
for end in (1000, 3000, 6000, 10000, 20000, 40000, 70000, Q):
    for ell in range(start, end+1):
        if prime[ell]:
            nr, nc, nb, nf = scan_block(ell)
            nblocks += 1
            nden += nr
            nclasses += nc
            nbounded += nb
            nell5 += nf
    print("through ell", end, "cumulative blocks, q, full q^5 hits:",
          nblocks, nden, sum(row[3] for row in stats), flush=True)
    start = end+1

assert (nblocks, nden) == (9527, 60073)
print("positive-defect unit classes:", nclasses)
print("bounded signed lifts / full ell^5 hits (counted once per block):",
      nbounded, nell5)
print("q_lo q_hi denominators bounded_L5 cofactor2 full_q5 high_k eligible wins")
for i, row in enumerate(stats):
    print(10001+10000*i, 20000+10000*i, *row)
print("totals:", *map(sum, zip(*stats)))
print("first full divisibility hits (ell,p,q,k,d):", samples)
```
