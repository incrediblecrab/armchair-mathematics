```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction

def gamma(r, n, h, m):
    u = comb(n, r-1) - comb(h, r-1) - r*m
    full = (1 << (r-1)) - 1
    beta = []
    for mask in range(full + 1):
        ranks = [j for j in range(1, r-1) if mask & (1 << (j-1))]
        k = ranks[-1] if ranks else 0
        if mask & (1 << (r-2)):
            count = comb(h, k) + m*comb(r, k) + u*comb(r-1, k)
        else:
            count = comb(n, k)
        beta.append(count * prod(comb(j, i) for i, j in zip(ranks, ranks[1:])))
    for j in range(r-1):
        bit = 1 << j
        for mask in range(full + 1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0, 0, 0]
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    assert g[0] == comb(n-1, r-1) - comb(h-1, r-1) - m
    return tuple(g)

def H(r, g):
    return tuple(sum(v*comb(r-1-2*i, j-i) for i,v in enumerate(g)
                     if 0 <= j-i <= r-1-2*i) for j in range(r))

def neighbors(num, den, M):
    if not den:
        return set()
    k = num // den
    return {i for i in (k, k+1) if 0 <= i <= M}

for r in (5, 6):
    rows = []
    for n in range(r+3, 33):
        # C is eligible precisely when its second-largest element is >= h.
        hist = [0]*(n+1)
        for C in combinations(range(n), r):
            if sum(C) % n == 0:
                hist[C[-2]] += 1
        for i in range(n-1, -1, -1):
            hist[i] += hist[i+1]
        for h in range(r+1, n-1):
            cap = (comb(n,r-1)-comb(h,r-1)) // r
            assert hist[h] <= cap
            g = gamma(r,n,h,0)
            step = tuple(y-x for x,y in zip(g,gamma(r,n,h,1)))
            assert gamma(r,n,h,cap) == tuple(x+cap*p for x,p in zip(g,step))
            rows.append((n,h,hist[h],cap,g,step))
    print("rank",r,"(n,h) pairs",len(rows),"gamma increments",set(z[-1] for z in rows))
    for mode in ("prefix","packing"):
        total = decreasing = bad = 0
        best = relbest = None
        mins = [None]*3
        separators = {k:None for k in (3,4,5,6,8,10)}
        for n,h,prefix,cap,(a,b,c),(p,q,s) in rows:
            M = prefix if mode == "prefix" else cap
            total += M+1
            def values(m):
                return (a+p*m,b+q*m,c+s*m)
            def disc(m):
                A,B,C = values(m)
                return B*B-4*A*C
            for m in {0,M}:
                g = values(m)
                for i,v in enumerate(g):
                    if mins[i] is None or v < mins[i]:
                        mins[i] = v
                for k,old in separators.items():
                    val = k*k*g[0]-k*g[1]+g[2]  # k^2 G(-1/k)
                    separators[k] = val if old is None else max(old,val)
            L = 2*b*q - 4*(a*s+c*p)
            Q = q*q - 4*p*s
            candidates = {0,M}
            if Q > 0:
                candidates |= neighbors(-L,2*Q,M)
            m = min(candidates,key=lambda i:(disc(i),i))
            record = (disc(m), (r,n,h,m), values(m), H(r,values(m)))
            best = record if best is None else min(best,record)
            bad += disc(m) < 0
            decreasing += M == 0 or max(L+Q,L+(2*M-1)*Q) < 0
            # For the scale-free gap D/b^2, the derivative of ac/b^2
            # has affine numerator and a positive denominator whenever b>0.
            if min(b,b+q*M)>0:
                def numerator(m):
                    A,B,C = values(m)
                    return (p*C+s*A)*B-2*q*A*C
                candidates = {0,M} | neighbors(-numerator(0),numerator(1)-numerator(0),M)
                for m in candidates:
                    row = (Fraction(disc(m),values(m)[1]**2),(r,n,h,m),values(m))
                    relbest = row if relbest is None else min(relbest,row)
        print(mode,"profiles",total,"negative-D slices",bad,"strictly decreasing-D slices",decreasing)
        print("  min gamma components",mins,"min D / parameters / gamma / H ascending",best)
        print("  min D/b^2",relbest,"max k^2 G(-1/k)",separators)
```
