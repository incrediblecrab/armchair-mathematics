```python
from math import gcd, isqrt
import numpy as np

# Strengthen the coverage certificate for the SAME completed V=32768 search.
# If three roots in an index interval of width <=16 agree modulo d,
# their outer root difference must be >= d*(V+1) to escape the search.
V, J, M = 32768, 16, 24
H = V + 1
divs = [d for d in range(1, M+1) if M % d == 0]
squares = sorted({x*x % M for x in range(M)})
intervals = [(a,b) for b in range(57) for a in range(max(0,b-J), b+1)]
aa, bb = np.array(intervals).T
ix = np.arange(len(aa))
n = np.arange(57)
slices = [np.flatnonzero(bb == b) for b in n]

def span(q, a, b):
    # floor(sqrt(1+b*q)-sqrt(1+a*q)), an upper bound for an
    # actual root difference when the first positive root is >=1.
    t = isqrt(1+b*q) - isqrt(1+a*q)
    k = (b-a)*q - t*t
    return t if k >= 0 and k*k >= 4*t*t*(1+a*q) else t-1

def certify(g):
    classes = [(t,A) for t in range(M) if gcd(t,M)==g for A in squares]
    values = np.array([(A+t*n) % M for t,A in classes])
    eligible = np.isin(values, squares)
    # table[d-index, interval, per-class occupancy limit, AP-class]
    table = np.empty((len(divs),len(ix),18,len(classes)), dtype=np.uint8)
    for z,d in enumerate(divs):
        counts, multiplicities = [], []
        for c in sorted({x*x % d for x in range(d)}):
            prefix = np.pad(np.cumsum(eligible & (values % d == c),axis=1),
                            ((0,0),(1,0)))
            counts.append((prefix[:,bb+1]-prefix[:,aa]).T)
            multiplicities.append(sum(x*x % d == c for x in range(d)))
        for k in range(18):
            table[z,:,k,:] = sum(np.minimum(count, k*r)
                                 for count,r in zip(counts,multiplicities))

    def upper(q):
        widths = np.array([span(q,a,b) for a,b in intervals], dtype=np.int64)
        caps = np.full((len(ix),len(classes)),17,dtype=np.uint8)
        for z,d in enumerate(divs):
            w = widths // d
            # In one root residue class, ordered roots r_l satisfy
            # r_(l+2)-r_l >= d*H and r_(l+1)-r_l >= d.
            k = np.minimum(17, 2*(w//H)+1+(w%H >= 1))
            caps = np.minimum(caps, table[z,ix,k,:])
        # Every prefix count is bounded by the previous prefix plus
        # the capacity of ANY final interval. Minimize over those cuts.
        f = np.zeros((58,len(classes)), dtype=np.int16)
        for b,idx in enumerate(slices):
            f[b+1] = (f[aa[idx]]+caps[idx]).min(axis=0)
        return f[-1]

    lo, hi = 0, 1 << 32
    while max(upper(hi)) < 13:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if max(upper(mid)) < 13:
            lo = mid
        else:
            hi = mid
    at_lo, at_hi = upper(lo), upper(hi)
    print("gcd(q,24) =",g,"certified through",lo,
          "max prefix bounds at cutoff and cutoff+1:",int(max(at_lo)),int(max(at_hi)),
          "first unresolved relaxed classes (q mod 24, first square mod 24):",
          [c for c,u in zip(classes,at_hi) if u>=13],flush=True)
    return lo

limits = [certify(g) for g in divs]
print("uniform modulus coverage:", min(limits), "last completed conic V:",V)
```
