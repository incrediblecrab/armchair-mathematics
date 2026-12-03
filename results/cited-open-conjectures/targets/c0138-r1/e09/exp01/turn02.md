```python
from collections import Counter, defaultdict
from math import gcd, isqrt
import numpy as np
from sympy import integer_nthroot

Q, K, H = 100000, 1000001, 2928
C = (K-1)**3 * K**5
assert H**15*C < Q**20 <= (H+1)**15*C
assert (K-15**5)*10001**5 > H  # Every high-k witness has p > 15q.

# Partition by largest exact prime power L; this run handles base primes <= 313.
top = [0]*(Q+1)
meta = {}
for ell in range(2, Q+1):
    if top[ell]:
        continue
    L, e = ell, 1
    while L <= Q:
        meta[L] = (ell, e)
        for q in range(L, Q+1, L):
            if top[q] < L:
                top[q] = L
        L, e = L*ell, e+1

blocks = defaultdict(list)
for q in range(10001, Q+1):
    blocks[top[q]].append(q)
selected = sorted(L for L in blocks if meta[L][0] <= 313)

def unit_seeds(ell):
    out = []
    for x in range(1, ell):
        a = pow(x, 5, ell)
        inv = pow(5*x**4, -1, ell) if ell != 5 else 0
        out.extend((x, d, inv) for d in range(a, H+1, ell))
    return out

seeds = {ell: unit_seeds(ell) for ell in {meta[L][0] for L in selected}}

def lifted(L, hi):
    ell, e = meta[L]
    m, roots = ell, seeds[ell]
    while m < L**5 and m <= hi:
        mod = m*ell
        if ell != 5:
            roots = [(x + m*((((d-pow(x, 5, mod))//m)*inv) % ell), d, inv)
                     for x, d, inv in roots]
        else:
            roots = [(x+t*m, d, inv) for x, d, inv in roots
                     if (pow(x, 5, mod)-d) % mod == 0 for t in range(5)]
        m = mod
    assert all(0 < x < m and (pow(x, 5, m)-d) % m == 0 for x, d, _ in roots)
    if ell == 5 and m >= 25:
        assert Counter(d for _, d, _ in roots) == {
            d: 5 for d in range(1, H+1) if d % 25 in (1, 7, 18, 24)}
    return m, roots

# Columns: denominators, bounded L^5 hits counted per q, cofactor^2 survivors,
# full q^5 hits, k>=K, eligible, wins. No defect power-class filter.
stats = [[0]*7 for _ in range(9)]
samples = []
for L in selected:
    qs = blocks[L]
    lo, hi = 15*qs[0]+1, isqrt(qs[-1]**3-1)
    m, roots = lifted(L, hi)
    L5 = L**5
    pp, dd = [], []
    for x, D, _ in roots:
        # A negative signed root for positive D gives positive p with defect -D.
        for r, d in ((x, D), (m-x, -D)):
            for p in range(lo+(r-lo) % m, hi+1, m):
                if m != L5 and (p**5-d) % L5:
                    continue
                pp.append(p)
                dd.append(d)
    pp, dd = np.asarray(pp, dtype=np.int64), np.asarray(dd, dtype=np.int64)
    for q in qs:
        row = stats[(q-10001)//10000]
        row[0] += 1
        keep = (pp > 15*q) & (pp <= isqrt(q**3-1))
        ps, ds = pp[keep], dd[keep]
        row[1] += ps.size
        t = q//L
        assert gcd(t, L) == 1
        if t > 1 and ps.size:
            u = t*t
            assert max((u-1)**2, (u-1)*hi, hi**2) < 2**63
            v = (ps*ps) % u
            keep = ((((v*v) % u)*ps) % u) == (ds % u)
            ps, ds = ps[keep], ds[keep]
        row[2] += ps.size
        q5 = q**5
        for p, d in zip(ps.tolist(), ds.tolist()):
            A = p**5
            k, rem = divmod(A-d, q5)
            if rem:
                continue
            row[3] += 1
            if len(samples) < 12:
                samples.append((L, p, q, k, d))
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
                      (p, q, k, 5, d, M, P, M*M-P**3), flush=True)

print("largest exact prime power has base <=313: completed blocks", len(selected),
      "of", len(blocks), "in full partition")
print("q_lo q_hi denominators bounded_L5 cofactor2 full_q5 high_k eligible wins")
for i, row in enumerate(stats):
    print(10001+10000*i, 20000+10000*i, *row)
print("totals:", *map(sum, zip(*stats)))
print("first full divisibility hits (L,p,q,k,d):", samples)
print("remaining blocks / denominators:", len(blocks)-len(selected),
      90000-sum(row[0] for row in stats))
```
