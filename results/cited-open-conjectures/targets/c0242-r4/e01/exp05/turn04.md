```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
C = 255
P = 1 << (2*C).bit_length()
primes = (521, 523, 541, 547, 557, 563)
X = sp.Symbol("X")
tests = {w: [(w+s) | (w-s) for s in range(w+1)] for w in range(2, C+1)}

def width(w, r):
    v = (r-w) % P
    return sum(1 << s for s, z in enumerate(tests[w]) if not v & z)

# Keep equal-mask triples separately: two identical masks cancel, but
# must come from distinct widths, and three equal masks need three widths.
spectra, singles = set(), set()
for r in range(P):
    freq = Counter(width(w, r) for w in tests)
    spectra.add(tuple(sorted(freq)))
    for k, count in freq.items():
        if count >= 2:
            singles.update(v for v in freq if v != k or count >= 3)

def add_band(out, keys, L, U):
    # For distinct ordered mask values a<b<c, enumerate only XORs whose
    # actual outer radius lies in [L,U]. Above U the high bits must cancel.
    lo, hi = 1 << L, 1 << (U+1)
    for k in range(max(2, bisect_left(keys, lo)), len(keys)):
        c = keys[k]
        head = 1 << (c.bit_length()-1)
        if c < hi:
            for j in range(1, k):
                v = keys[j] ^ c
                if keys[j] < head:
                    out.update(v ^ a for a in keys[:j])
                else:
                    out.update(t for a in keys[:j] if (t := v ^ a) >= lo)
        else:
            top = bisect_left(keys, head)
            for j in range(max(1, top), k):
                v = keys[j] ^ c
                prefix = v & -hi
                i0 = bisect_left(keys, prefix, 0, top)
                i1 = bisect_left(keys, prefix+hi, i0, top)
                out.update(t for a in keys[i0:i1] if (t := v ^ a) >= lo)

for keys in sorted(spectra, key=len)[::31]:
    small = keys[::max(1, len(keys)//14)]
    ref = {a^b^c for a,b,c in combinations(small,3)} - {0}
    for L in range(0,C+1,32):
        got = set()
        add_band(got, small, L, L+31)
        assert got == {u for u in ref if L <= u.bit_length()-1 <= L+31}

# A0(x) = H(x) prod_{i=1}^h(x-i) / prod_{i=1}^d(x+i).
# A2(m) = m^2 (A0(m)-A0(m-1)). For m>4096 both prefactors are
# nonzero, so H must have adjacent roots modulo every prime.
tables = {}
for p in primes:
    assert p > 2*C and sp.isprime(p)
    x = np.arange(p, dtype=np.int64)
    inv = np.array([1]+[pow(i,-1,p) for i in range(1,p)], dtype=np.int64)
    K = np.ones((C+1,p), dtype=np.int64)
    for s in range(1,C+1):
        a = (x-s) % p
        a[s] = 1
        K[s] = -K[s-1]*a*inv[(x+s) % p] % p
    tables[p] = K.astype(np.int16)

def sieve(us, h, d, p):
    s = np.arange(h,d+1)[:,None]
    x = np.arange(p)[None,:]
    vanish = ((h < x) & (x <= s)) | ((s < p-x) & (p-x <= d))
    T = np.where(vanish, 0, tables[p][h:d+1]).astype(np.float64)
    kept = []
    size = (d+8)//8
    for i in range(0,len(us),512):
        block = us[i:i+512]
        raw = b"".join(u.to_bytes(size,"little") for u in block)
        b = np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,size),
                          axis=1,bitorder="little")[:,h:d+1].astype(np.int8)
        diff = b.copy()
        diff[:,:-1] -= b[:,1:]
        # Products and every partial sum are integers of magnitude < 2^53.
        z = (diff.astype(np.float64) @ T).astype(np.int32) % p == 0
        ok = (z[:,0] & z[:,-1]) | (z[:,:-1] & z[:,1:]).any(axis=1)
        kept.extend(block[j] for j in np.flatnonzero(ok))
    return kept

def exact_H(h, d, u):
    one = sp.Poly(1,X,domain=sp.ZZ)
    suffix = [one]*(d-h+1)
    for s in range(d-1,h-1,-1):
        suffix[s-h] = suffix[s+1-h]*sp.Poly(X+s+1,X,domain=sp.ZZ)
    H, prefix = one*0, one
    for s in range(h,d+1):
        diff = ((u >> s) & 1)-((u >> (s+1)) & 1)
        if diff:
            H += diff*(-1)**s*prefix*suffix[s-h]
        prefix *= sp.Poly(X-s-1,X,domain=sp.ZZ)
    return H

distinct, after, residual = 0, Counter(), []
print("C, period, triples, uniform-period cases:",
      C,P,comb(C-1,3),P*comb(C-1,3),flush=True)
for L in range(0,C+1,16):
    U = min(C,L+15)
    masks = {u for u in singles if L <= u.bit_length()-1 <= U}
    for keys in spectra:
        add_band(masks, keys, L, U)
    distinct += len(masks)
    groups = defaultdict(list)
    for u in masks:
        t = u ^ (u >> 1)
        groups[(t & -t).bit_length()-1,u.bit_length()-1].append(u)
    del masks
    for (h,d), us in groups.items():
        for p in primes:
            us = sieve(us,h,d,p)
            after[p] += len(us)
            if not us:
                break
        residual.extend((h,d,u) for u in us)
    del groups
    if U % 64 == 63:
        print("Through actual radius",U,"distinct",distinct,"survivors",
              [after[p] for p in primes],"seconds",round(monotonic()-start,1),flush=True)

degrees, roots, hits = Counter(), Counter(), []
for h,d,u in residual:
    H = exact_H(h,d,u)
    G = H.gcd(H.shift(-1))
    degrees[int(G.degree())] += 1
    for z in G.ground_roots():
        if not z.is_Integer:
            continue
        m = int(z)
        roots[m] += 1
        if m <= 4096:
            continue
        ws = {w:width(w,m) for w in tests}
        for a,b,c in combinations(ws,3):
            if ws[a]^ws[b]^ws[c] == u:
                radii = [s for s in range(d+1) if u >> s & 1]
                moments = [sum((1 if s==0 else 2)*(-1)**s*s**j*comb(2*m,m+s)
                               for s in radii) for j in (0,2)]
                assert moments == [0,0]
                hits.append((a,b,c,m,radii,moments))
print("Distinct nonempty masks:",distinct)
print("Successive modular survivors:",[(p,after[p]) for p in primes])
print("Residual gcd degrees, integer roots:",sorted(degrees.items()),sorted(roots.items()))
print("Admissible hits:",len(hits),hits[:5])
```
