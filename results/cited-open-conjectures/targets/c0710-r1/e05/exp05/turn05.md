```python
from math import gcd, isqrt
from itertools import combinations
from fractions import Fraction
from collections import Counter
import numpy as np

# Strengthen the five-template determinant search using all ten triples.
# Write h_T=gcd(middle-first,last-first) and b_T=(last-first)/h_T.
# For p^a || g, the five offsets occupy at most two classes mod p^a:
# 0 and -u/v. Both u and v are units mod g by primitivity. Thus at
# least one triple agrees mod p^a, and g divides the product of h_T.
# The product of raw triple widths is <= W^10/4: the widths of
# triples 012 and 234 sum to W. Since 18g >= W(W+1), if every
# b_T > B then 4(B+1)^10*(W+1) <= 18 W^9.
B = 4096
width_bound = 1
while 4*(B+1)**10*(width_bound+2) > 18*(width_bound+1)**9:
    width_bound += 1
print("five-template widths guaranteed covered:", width_bound, flush=True)

# Exhaust all affine images of primitive triples (0,e,w), w<=B,
# with square indices (0,n,s) inside a five-block of index span <=18.
# Those indices determine u/v uniquely: U=n*w^2-s*e^2, V=s*e-n*w.
# The progression with first square U^2 has step 4*V*w*e*(w-e).
# Do not assume the anchor triple contains either end of the five-block.
primes = (23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
          97,101,103,107,109,113,127,131)
tables = {}
for s in range(2, 19):
    for n in range(1, s):
        js = [j for j in range(s-18, 19) if j not in (0,n,s)]
        for p in primes:
            sq = {j*j % p for j in range(p)}
            tab = []
            for r in range(p+1):
                e,w = (r,1) if r < p else (1,0)
                U = (n*w*w-s*e*e) % p
                D = (4*(s*e-n*w)*w*e*(w-e)) % p
                tab.append(sum(1 << (j+18) for j in js if (U*U+j*D) % p in sq))
            tables[s,n,p] = np.array(tab, dtype=np.uint64)
invs = {p: np.array([0]+[pow(i,-1,p) for i in range(1,p)], dtype=np.int32)
        for p in primes}

blocks = set()
admissible = filtered = 0
for w0 in range(2, B+1, 96):
    es, ws = [], []
    for w in range(w0, min(w0+96,B+1)):
        e = np.arange(1,w,dtype=np.int32)
        e = e[np.gcd(e,w)==1]
        es.append(e)
        ws.append(np.full(e.size,w,dtype=np.int32))
    E, W = np.concatenate(es), np.concatenate(ws)
    E2, W2 = E*E, W*W
    projective = {}
    for p in primes:
        wm = W % p
        projective[p] = np.where(wm, (E % p)*invs[p][wm] % p, p).astype(np.uint8)
    for s in range(2,19):
        for n in range(1,s):
            ids = np.flatnonzero((s*E > n*W) & (n*W2 > s*E2))
            admissible += ids.size
            mask = None
            for z,p in enumerate(primes):
                m = tables[s,n,p][projective[p][ids]]
                mask = m if mask is None else mask & m
                if z in (4,8,12,16,20,23):
                    keep = (mask & (mask-np.uint64(1))) != 0
                    ids, mask = ids[keep], mask[keep]
                    if not ids.size:
                        break
            filtered += ids.size
            for i, bits in zip(ids, mask):
                e,w,bits = int(E[i]),int(W[i]),int(bits)
                U,V = n*w*w-s*e*e, s*e-n*w
                D = 4*V*w*e*(w-e)
                assert U*U+n*D == (U+2*V*e)**2 and U*U+s*D == (U+2*V*w)**2
                extra = []
                while bits:
                    bit = bits & -bits
                    j = bit.bit_length()-19
                    bits -= bit
                    val = U*U+j*D
                    if val > 0 and isqrt(val)**2 == val:
                        extra.append(j)
                for j,k in combinations(extra,2):
                    ix = sorted((0,n,s,j,k))
                    if ix[-1]-ix[0] > 18:
                        continue
                    roots = tuple(isqrt(U*U+t*D) for t in ix)
                    d = gcd(*roots)
                    blocks.add((tuple(t-ix[0] for t in ix), tuple(r//d for r in roots)))
print("admissible anchor images / modular survivors:", admissible, filtered)
print("distinct (5 indices, primitive roots) blocks:", len(blocks), flush=True)

widths, steps, scores = Counter(), Counter(), Counter()
cert = None
for ix,roots in sorted(blocks):
    h = gcd(*(r-roots[0] for r in roots[1:]))
    widths[(roots[-1]-roots[0])//h] += 1
    G = gcd(*(r*r-roots[0]**2 for r in roots[1:]))
    step = Fraction(roots[-1]**2-roots[0]**2,ix[-1])
    assert (G/step).denominator == 1
    steps[int(G/step)] += 1
    d = step.denominator
    A,D = (d*roots[0])**2, d*step.numerator
    assert all(A+j*D == (d*r)**2 for j,r in zip(ix,roots))
    lo = ix[-1]-56
    hits = [j for j in range(lo,57) if A+j*D >= 0 and isqrt(A+j*D)**2 == A+j*D]
    for start in range(lo,1):
        inside = tuple(j-start for j in hits if start <= j <= start+56)
        scores[len(inside)] += 1
        rec = (-len(inside), D, A+start*D, inside)
        if cert is None or rec < cert:
            cert = rec
print("largest realized five-template width:", max(widths), "step refinements:", sorted(steps.items()))
print("window histogram:", sorted(scores.items()), "best (-count,q,a,indices):", cert)
```
