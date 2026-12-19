```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[k] = "1"

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
C = 511
P = 1 << (2*C).bit_length()
X = sp.Symbol("X")
tests = {w: [(w+s) | (w-s) for s in range(w+1)] for w in range(2,C+1)}

def width(w, m):
    v = (m-w) % P
    return sum(1 << s for s,z in enumerate(tests[w]) if not v & z)

spectra, singles = set(), set()
for r in range(P):
    freq = Counter(width(w,r) for w in tests)
    spectra.add(tuple(sorted(freq)))
    for k, count in freq.items():
        if count >= 2:
            singles.update(v for v in freq if v != k or count >= 3)

def add_band(out, keys, L, U):
    lo, hi = 1 << L, 1 << (U+1)
    for k in range(max(2,bisect_left(keys,lo)),len(keys)):
        c = keys[k]
        head = 1 << (c.bit_length()-1)
        if c < hi:
            for j in range(1,k):
                v = keys[j] ^ c
                if keys[j] < head:
                    out.update(v ^ a for a in keys[:j])
                else:
                    out.update(t for a in keys[:j] if (t := v ^ a) >= lo)
        else:
            top = bisect_left(keys,head)
            for j in range(max(1,top),k):
                v = keys[j] ^ c
                prefix = v & -hi
                i0 = bisect_left(keys,prefix,0,top)
                i1 = bisect_left(keys,prefix+hi,i0,top)
                out.update(t for a in keys[i0:i1] if (t := v ^ a) >= lo)

def bits(us, d):
    size = (d+8)//8
    buf = b"".join(u.to_bytes(size,"little") for u in us)
    return np.unpackbits(np.frombuffer(buf,np.uint8).reshape(-1,size),
                         axis=1,bitorder="little")[:,:d+1].astype(np.int8)

# For fixed u, A0(m) and A0(m-1) must both vanish. In either
# representation A0 = sum a_s W_s, sum by parts once, giving the
# prefix sums S_s against V_s(m)=W_s(m)-W_{s+1}(m)>0 up to the
# last positive W. For W=R_s, V_s(m-1)/V_s(m)=(m-s)(m+s+1)/m^2.
# For W=prod_{i=1}^s (m-i)/(m+i), the ratio is
# (m^2-(s+1)^2)/(m(m-1)). Both decrease strictly through the
# support of V(m), including its last index where the ratio is zero.
# Thus S_s must have at least two sign changes after deleting zeros.
# The tail of S beyond d is constant and adds no sign changes.
def two_changes(coeff):
    S = np.cumsum(coeff, axis=1, dtype=np.int16)
    first = S[np.arange(len(S)),(S!=0).argmax(axis=1)]
    S *= np.sign(first)[:,None]
    return (np.maximum.accumulate(S<0,axis=1) & (S>0)).any(axis=1)

def prune(us,h,d):
    alt = (1-2*(np.arange(d+1)%2)).astype(np.int8)
    coeff = 2*alt
    coeff[0] = 1
    mid, kept = 0, []
    for i in range(0,len(us),1024):
        block = us[i:i+1024]
        b = bits(block,d)
        idx = np.flatnonzero(two_changes(b*coeff))
        mid += len(idx)
        if not len(idx):
            continue
        v = b[idx,h:].copy()
        v[:,:-1] -= b[idx,h+1:]
        idx = idx[two_changes(v*alt[h:])]
        kept.extend(block[j] for j in idx)
    return mid,kept

def table(d,p):
    x = np.arange(p,dtype=np.int64)
    inv = np.array([1]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    K = np.ones((d+1,p),dtype=np.int64)
    for s in range(1,d+1):
        a = (x-s)%p
        a[s] = 1
        K[s] = -K[s-1]*a*inv[(x+s)%p] % p
    return K.astype(np.int16)

def sieve(us,h,d,p,K):
    s = np.arange(h,d+1)[:,None]
    x = np.arange(p)[None,:]
    vanish = ((h<x)&(x<=s)) | ((s<p-x)&(p-x<=d))
    T = np.ascontiguousarray(np.where(vanish,0,K[h:d+1]).T,dtype=np.float32)
    # A vertex cover of the residue cycle: only evaluate the neighbors
    # of a cover vertex when the polynomial actually vanishes there.
    cover = np.r_[np.arange(1,p,2),p-1]
    Tc = np.ascontiguousarray(T[cover].T)
    ip = np.float32(1/p)
    kept = []
    for i in range(0,len(us),512):
        block = us[i:i+512]
        b = bits(block,d)[:,h:].astype(np.float32)
        b[:,:-1] = b[:,:-1]-b[:,1:]
        Z = b @ Tc
        # All dot products have modulus < 2^20, so are exact in
        # binary32; for an integer multiple of p, rounding Z/p recovers
        # its quotient exactly, and no nonmultiple can pass the equality.
        ii,jj = np.nonzero(Z == np.rint(Z*ip)*np.float32(p))
        if not len(ii):
            continue
        ev = cover[jj]
        rows = b[ii]
        ok = np.zeros(len(ii),dtype=bool)
        for k in (-1,1):
            v = np.einsum("ij,ij->i",rows,T[(ev+k)%p]).astype(np.int32)
            ok |= v%p == 0
        kept.extend(block[j] for j in np.unique(ii[ok]))
    return kept

def exact_H(h,d,u):
    one = sp.Poly(1,X,domain=sp.ZZ)
    suffix = [one]*(d-h+1)
    for s in range(d-1,h-1,-1):
        suffix[s-h] = suffix[s+1-h]*sp.Poly(X+s+1,X,domain=sp.ZZ)
    H, pre = one*0, one
    for s in range(h,d+1):
        diff = ((u>>s)&1)-((u>>(s+1))&1)
        if diff:
            H += diff*(-1)**s*pre*suffix[s-h]
        pre *= sp.Poly(X-s-1,X,domain=sp.ZZ)
    return H

def hit(u,m):
    ws = {w:width(w,m) for w in tests}
    pairs = {}
    for c in ws:
        if (v := u^ws[c]) in pairs:
            a,b = pairs[v]
            radii, weights = [], []
            R = Fraction(1)
            for s in range(u.bit_length()):
                if u>>s & 1:
                    radii.append(s)
                    weights.append((1 if not s else 2)*(-1)**s*R)
                R *= Fraction(m-s,m+s+1)
            for j in range(0,2*len(radii)+1,2):
                mom = sum(k*s**j for k,s in zip(weights,radii))
                if mom:
                    assert j >= 4
                    return (a,b,c,m,radii,j,str(mom))
            raise AssertionError("nonempty support has a nonzero Vandermonde moment")
        for a in range(2,c):
            pairs.setdefault(ws[a]^ws[c],(a,c))
    return None

print("width limit, period, triples, uniform-period cases, distinct spectra:",
      C,P,comb(C-1,3),P*comb(C-1,3),len(spectra),flush=True)

total = np.zeros(8,dtype=np.int64)
hits = []
last = -1
class Budget(Exception):
    pass
def checkpoint():
    if monotonic()-start > 276:
        raise Budget

try:
    for L in range(0,C+1,8):
        U = L+7
        masks = {u for u in singles if L<=u.bit_length()-1<=U}
        for j,keys in enumerate(spectra):
            if j%16==0:
                checkpoint()
            add_band(masks,keys,L,U)
        ct = np.zeros(8,dtype=np.int64)
        ct[0] = len(masks)
        groups = defaultdict(list)
        for u in masks:
            t = u^(u>>1)
            groups[(t&-t).bit_length()-1,u.bit_length()-1].append(u)
        del masks
        primes, tables = [], {}
        p = max(127,2*U)
        for _ in range(5):
            p = int(sp.nextprime(p))
            primes.append(p)
            tables[p] = table(U,p)
        for ig,((h,d),us) in enumerate(groups.items()):
            if ig%32==0:
                checkpoint()
            mid,us = prune(us,h,d)
            ct[1] += mid
            ct[2] += len(us)
            for j,p in enumerate(primes):
                if not us:
                    break
                us = sieve(us,h,d,p,tables[p])
                ct[3+j] += len(us)
            for u in us:
                H = exact_H(h,d,u)
                for z in H.gcd(H.shift(-1)).ground_roots():
                    if z.is_Integer and int(z)>4096:
                        candidate = hit(u,int(z))
                        if candidate:
                            hits.append(candidate)
                            print("CERTIFIED HIT",candidate,flush=True)
        total += ct
        last = U
        del groups
        if U%32==31 or U>=383:
            print("through support radius",U,"counts",total.tolist(),
                  "seconds",round(monotonic()-start,1),flush=True)
except Budget:
    print("Time cutoff: excluding the incomplete band from all counts.",flush=True)

print("FINAL: all widths through",C,"with actual radius at most",last,
      "; hence all triples with c <=",last,"for every m>4096.")
print("Counts: distinct nonempty; original prefix survivors; transition prefix survivors;"
      " successive modular survivors:",total.tolist())
print("Admissible counterexamples:",len(hits),hits[:3])
```
