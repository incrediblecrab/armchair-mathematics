```python
from math import isqrt
from fractions import Fraction
from sympy import primerange
import numpy as np

# Extend the shell test to all tight cases h=M_R, plus the smallest
# feasible h/k in each band. Equality is impossible for h>k.
bands = [(97, 192), (193, 384)]
chosen = {}
nearest = {}
for lo, hi in bands:
    scanned = excluded = tight = 0
    best = None
    for p in map(int, primerange(2*(lo-1)**2 + 2, 2*hi**2 + 2)):
        m = (p-1)//2
        k = 1 + isqrt(m-1)
        h = k*k-m
        if h > k:
            continue
        scanned += 1
        M = sum(pow(4*j-1, m, p) == 1 for j in range(1, k+1))
        if M > h:
            excluded += 1
            continue
        row = (p, k, h, M)
        if M == h:
            tight += 1
            chosen[p] = row
        key = (Fraction(h, k), p)
        if best is None or key < best[0]:
            best = (key, row)
    row = best[1]
    chosen[row[0]] = row
    nearest[lo] = row[0]
    print("band, primes with h<=k, M>h, M=h, min feasible (p,k,h,M):",
          (lo, hi), scanned, excluded, tight, row, flush=True)

def full(c, p, m):
    # D_r=r! Q_r(c); divide out the product of factorials at the end.
    a = b = w = fac = den = 1
    for r in range(2, m+1):
        a, b = b, ((2*r-1)*(1 if r & 1 else c)*b - (r-1)**2*a) % p
        if b == 0:
            return 0, r
        fac = fac*r % p
        den = den*fac % p
        w = w*b % p
    return w*pow(den, -1, p) % p, 0

def profile(p, k, h, M):
    m, R = (p-1)//2, 2*k
    t = np.arange(1, m+1, dtype=np.int64)
    sq = np.zeros(p, dtype=bool)
    sq[0] = True
    sq[t*t % p] = True
    cs = np.flatnonzero(~sq)
    assert len(cs) == m and np.count_nonzero(sq[3:4*k:4]) == M
    assert (2*R)*(p-1)**2 + R**2*(p-1) < 2**63
    a = np.ones_like(cs)
    b = a.copy()
    first = np.zeros(m, dtype=np.int32)
    I = cross = 0
    for r in range(2, R+1):
        u = 2*r-1 if r & 1 else (2*r-1)*cs
        a, b = b, (u*b - (r-1)**2*a) % p
        hit = b == 0
        I += int(np.count_nonzero(hit))
        first[hit & (first == 0)] = r
        # Once the spent degrees minus distinct hits exceed h,
        # even perfect use of all remaining degrees cannot cover F by R.
        if not cross and r*r//4 - np.count_nonzero(first) > h:
            cross = r
    C = int(np.count_nonzero(first))
    A, B, S = k*k-I, I-C, m-C
    assert A >= M and S == A+B-h
    for i in np.flatnonzero(first == 0):
        c = int(cs[i])
        w, zero = full(c, p, m)
        if w:
            assert cross and pow(c, m, p) == p-1
            break
        first[i] = zero
    else:
        assert np.all(first > 0)
        print("COUNTEREXAMPLE:", p, "complete (c,first zero) table:",
              list(zip(cs.tolist(), first.tolist())))
        raise SystemExit
    s0 = isqrt(4*h)
    while s0*s0//4 <= h:
        s0 += 1
    return dict(p=p,k=k,h=h,M=M,R=R,m=m,A=A,B=B,S=S,c=c,W=w,
                cross=cross,s0=s0)

rows = [profile(*row) for _, row in sorted(chosen.items())]
print("Full-cutoff witnesses:", len(rows))
for lo, hi in bands:
    band = [x for x in rows if lo <= x['k'] <= hi]
    eq = [x for x in band if x['h'] == x['M']]
    frac = min(eq, key=lambda x: (Fraction(x['S'], x['m']), x['p']))
    delay = max(eq, key=lambda x: (x['cross']-x['s0'], -x['p']))
    largest = max(eq, key=lambda x: x['p'])
    print("tight shells in band", (lo,hi), "count", len(eq),
          "sum S_R / sum m", sum(x['S'] for x in eq), "/", sum(x['m'] for x in eq),
          "sum A, sum B", sum(x['A'] for x in eq), sum(x['B'] for x in eq),
          "min S_R/m", frac['S'], "/", frac['m'], "at", frac['p'],
          "max excess-loss detection delay over first possible rank",
          delay['cross']-delay['s0'], "at", delay['p'])
    ids = {nearest[lo], frac['p'], delay['p'], largest['p']}
    print("p k h M R A B S_R m first_possible_rank first_excess_rank c W")
    for x in band:
        if x['p'] not in ids:
            continue
        p, c, m = x['p'], x['c'], x['m']
        a = b = w = 1
        for r in range(2, m+1):
            a, b = b, (((2*r-1)*(1 if r & 1 else c)*b-(r-1)*a)*pow(r,-1,p)) % p
            w = w*b % p
        assert w == x['W'] != 0
        print(*(x[t] for t in ('p','k','h','M','R','A','B','S','m','s0','cross','c','W')))
```
