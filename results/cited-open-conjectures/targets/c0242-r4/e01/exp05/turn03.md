```python
from os import environ
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    environ[name] = "1"

from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
C = 127
period = 1 << (2*C).bit_length()
primes = (257, 263, 269, 271, 277, 281, 283)
X = sp.Symbol("X")
tests = {w: [(w+s) | (w-s) for s in range(w+1)] for w in range(2, C+1)}

def width(w, m):
    v = (m-w) % period
    return sum(1 << s for s, z in enumerate(tests[w]) if not v & z)

# A repeated pair of equal width masks cancels, but still requires two
# distinct widths. Process multiplicities before deduplicating XOR outputs.
def all_xors(freq):
    keys = list(freq)
    result = set()
    for j, b in enumerate(keys):
        tail = keys[j+1:]
        for a in keys[:j]:
            ab = a ^ b
            result.update(ab ^ c for c in tail)
    for k in keys:
        if freq[k] >= 2:
            result.update(v for v in keys if v != k or freq[k] >= 3)
    return result

masks = set()
for r in range(period):
    ws = [width(w, r) for w in tests]
    if r % 19 == 0:
        assert all_xors(Counter(ws[:20])) == {a^b^c for a,b,c in combinations(ws[:20], 3)}
    masks.update(all_xors(Counter(ws)))
masks.discard(0)
groups = defaultdict(list)
for u in masks:
    v = u ^ (u >> 1)
    h = (v & -v).bit_length()-1
    d = u.bit_length()-1
    groups[h,d].append(u)
print("C, period, triples, uniform-period cases, distinct nonempty masks, groups:",
      C, period, comb(C-1,3), period*comb(C-1,3), len(masks), len(groups), flush=True)
del masks

# K_s = (-1)^s prod_{i=1}^s (x-i)/(x+i), with zero factors replaced
# by 1 separately upstairs and downstairs. At each x modulo p>2C,
# reinsert the explicit zero factors of each cleared, trimmed basis row.
tables = {}
for p in primes:
    assert p > 2*C and sp.isprime(p)
    x = np.arange(p, dtype=np.int64)
    inv = np.array([1] + [pow(i, -1, p) for i in range(1,p)], dtype=np.int64)
    K = np.ones((C+1, p), dtype=np.int64)
    for s in range(1,C+1):
        a = (x-s) % p
        a[s] = 1
        K[s] = -K[s-1]*a*inv[(x+s) % p] % p
    tables[p] = K

def test_matrix(h, d, p):
    s = np.arange(h, d+1)[:,None]
    x = np.arange(p)[None,:]
    vanish = ((h < x) & (x <= s)) | ((s < p-x) & (p-x <= d))
    return np.where(vanish, 0, tables[p][h:d+1]).astype(np.float64)

def exact_H(h, d, u):
    one = sp.Poly(1, X, domain=sp.ZZ)
    suffix = [one]*(d-h+1)
    for s in range(d-1,h-1,-1):
        suffix[s-h] = suffix[s+1-h]*sp.Poly(X+s+1, X, domain=sp.ZZ)
    H, prefix = one*0, one
    for s in range(h,d+1):
        diff = ((u >> s) & 1) - ((u >> (s+1)) & 1)
        if diff:
            H += diff*(-1)**s*prefix*suffix[s-h]
        prefix *= sp.Poly(X-s-1, X, domain=sp.ZZ)
    return H

def unpack(words, h, d):
    size = (d+8)//8
    raw = b"".join(u.to_bytes(size, "little") for u in words)
    b = np.unpackbits(np.frombuffer(raw, np.uint8).reshape(-1,size),
                      axis=1, bitorder="little")[:,h:d+1].astype(np.int8)
    diff = b.copy()
    diff[:,:-1] -= b[:,1:]
    return diff

after = Counter()
residual = []
for ig, ((h,d), us) in enumerate(sorted(groups.items())):
    for p in primes:
        T = test_matrix(h, d, p)
        if ig % 177 == 0 and p == primes[0]:
            # Check all field elements, including the removable singularities.
            H = exact_H(h, d, us[0])
            co = [int(c) % p for c in H.all_coeffs()]
            xx = np.arange(p, dtype=np.int64)
            vals = np.zeros_like(xx)
            for k in co:
                vals = (vals*xx+k) % p
            assert np.array_equal(vals == 0,
                                  (unpack(us[:1],h,d) @ T)[0].astype(np.int32) % p == 0)
        kept = []
        for i in range(0,len(us),512):
            block = us[i:i+512]
            # Dot products are exact integers: |sum| <= (C+1)(p-1) < 2^53.
            vals = (unpack(block,h,d).astype(np.float64) @ T).astype(np.int32)
            z = vals % p == 0
            idx = np.flatnonzero((z & np.roll(z,1,axis=1)).any(axis=1))
            kept.extend(block[j] for j in idx)
        us = kept
        after[p] += len(us)
        if not us:
            break
    residual.extend((h,d,u) for u in us)

print("Surviving masks after each prime:", [(p,after[p]) for p in primes], flush=True)
gdegrees, root_counts, hits = Counter(), Counter(), []
for h,d,u in residual:
    H = exact_H(h,d,u)
    G = H.gcd(H.shift(-1))
    gdegrees[int(G.degree())] += 1
    for z in G.ground_roots():
        if not z.is_Integer:
            continue
        m = int(z)
        root_counts[m] += 1
        if m <= 4096:
            continue
        ws = {w:width(w,m) for w in tests}
        for a,b,c in combinations(ws,3):
            if ws[a]^ws[b]^ws[c] != u:
                continue
            radii = [s for s in range(d+1) if u >> s & 1]
            # Actual signed binomial moments with the global sign removed.
            moments = [sum((1 if not s else 2)*(-1)**s*s**j*comb(2*m,m+s)
                           for s in radii) for j in (0,2)]
            assert moments == [0,0]
            hits.append((a,b,c,m,radii,moments))
print("Residual exact gcd degrees:", sorted(gdegrees.items()))
print("Residual integer common roots and mask counts:", sorted(root_counts.items()))
print("Admissible hits:", len(hits), hits[:5], "seconds:", round(monotonic()-start,1))
```
