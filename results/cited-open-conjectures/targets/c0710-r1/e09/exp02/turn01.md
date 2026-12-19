```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

W = 56
rows = [(h,t,m) for t in range(1,W) for m in range(1,W-t+1)
        for h in range(1,W+1) if h != t and h != t+m]
H,T,M = np.array(rows, dtype=np.int64).T.copy()
C = 2*T+M-H
M2,H2 = M*M,H*H

# (A,B) represents the reduced anchor/step ratio. At zero anchor
# retain h instead, since the step is a rational square times h.
anchors = {}
solutions = Counter()
def record(h,t,m,k,l,u,v):
    if v < 0:
        u,v = -u,-v
    if u < v:
        return
    g = gcd(u,v)
    u,v = u//g,v//g
    # Multiply anchor F and step r=u/v by the square (2*k*v)^2.
    a = (h*v-k*k*u)**2
    q = 4*k*k*u*v
    for i in (0,h,t,t+m):
        x = a+i*q
        assert isqrt(x)**2 == x
    g = gcd(a,q)
    key = (a//g,q//g) if a else (0,h)
    span = max(h,t+m)
    if span < anchors.get(key,W+1):
        anchors[key] = span
    solutions["equal" if k == l else "unequal"] += 1

# Replacing k,l by k/g,l/g and r by g^2*r preserves both
# anchor/step ratios. Thus k=l reduces to k=l=1. This also handles
# diameter < D/2: both pairs then have the same sum S, so use r=S^2/q.
for h,t,m in rows:
    c = 2*t+m-h
    if c:
        record(h,t,m,1,1,m*m-h*h,2*c)
    else:
        assert m != h

mod = 64*63*65
z = np.arange(mod,dtype=np.int64)
sqres = np.zeros(mod,dtype=bool)
sqres[z*z % mod] = True
coefficient_pairs = 0
for k in range(1,113):
    for l in range(1,113):
        if k == l or gcd(k,l) != 1:
            continue
        s,n = sorted((k,l))
        # Pair means in index units are (k^2*r+h^2/(k^2*r))/4.
        # They differ by at most 56, and r >= 1.
        if (n*n-s*s-4*W)*s*s > W*W:
            continue
        coefficient_pairs += 1
        kk,ll,kl = k*k,l*l,k*l
        # All intermediate arrays have absolute entries < 10^13.
        disc = (kl*C)**2 - (ll-kk)*(kk*M2-ll*H2)
        for j in np.flatnonzero((disc >= 0) & sqres[disc % mod]):
            d = int(disc[j])
            b = isqrt(d)
            if b*b != d:
                continue
            h,t,m = rows[j]
            n0 = kl*(2*t+m-h)
            den = kl*(ll-kk)
            record(h,t,m,k,l,n0+b,den)
            if b:
                record(h,t,m,k,l,n0-b,den)
print("disjoint index placements:",len(rows),
      "coprime unequal coefficient pairs:",coefficient_pairs,
      "rational solutions r>=1:",dict(solutions),
      "anchored models:",len(anchors),flush=True)

seen = set()
hist = Counter()
mask = (1 << (W+1))-1
best = -1
witness = None
tested = 0
for (A,B),span in anchors.items():
    if not A:
        a,q = 0,B
        zn,zd = 0,1
    else:
        # A^2+AB*i is a square rescaling of the integer model.
        a,q = (A,B) if isqrt(A)**2 == A else (A*A,A*B)
        zn,zd = A,B
    left = span-W
    hits = positive = 0
    for i in range(left,W+1):
        x = a+i*q
        if x >= 0 and isqrt(x)**2 == x:
            bit = 1 << (i-left)
            hits |= bit
            if x:
                positive |= bit
    for start in range(left,1):
        tested += 1
        shift = start-left
        p = (positive >> shift) & mask
        assert p
        f = (p & -p).bit_length()-1
        # Reduced initial-term/step ratio and first positive hit:
        # equal keys imply the two windows differ by a rational square.
        key = (zn+start*zd,zd,f)
        window = (hits >> shift) & mask
        count = window.bit_count()
        assert count >= 4
        if key not in seen:
            seen.add(key)
            hist[count] += 1
        initial = a+start*q
        if count > best or (count == best and (q,abs(initial),initial) < witness[:3]):
            best = count
            witness = (q,abs(initial),initial,
                       [i for i in range(W+1) if (window >> i) & 1])
print("containing windows before/after square-scale dedup:",tested,len(seen))
print("distinct-window histogram:",sorted(hist.items()))
print("maximum:",best,"witness (q,|a|,a,indices):",witness)
print("benchmark indices:",[i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i])
print("odd-step square residues mod 64:",sorted({i*i % 64 for i in range(64)}))
# For v2(q)=1, primitive square hits occupy one class modulo 4.
# Fermat's four-squares theorem forbids four consecutive compressed hits.
print("max no-four-consecutive mask weight in 15 slots:",
      max(x.bit_count() for x in range(1<<15)
          if not (x & (x>>1) & (x>>2) & (x>>3))))
```
