```python
from math import gcd
import numpy as np

# Seek a certificate uniform in the modulus: in one fixed wraparound
# zone and residue class, a whole interval of phases s=(dx mod m)/m
# yields a diagonal cube. Use exact integer grids, not sample points.
G, T = 32, 96
boxes = np.array([(b,u,v) for b in range(G)
                  for u in range(G) for v in range(u,G)])
b,u,v = boxes.T
full = (1 << len(b)) - 1
M = []
for w in range(G):
    row = []
    for r in range(3):
        good = np.ones(len(b), dtype=bool)
        for carry in (0,1):
            t = (w+b+carry) % G
            lo = (t > u).astype(int) + (t > v)
            hi = (t >= u).astype(int) + (t >= v)
            for f in range(3):
                keep = ((r-f)%3 == 1) | (((r-f)%3 == 2) & (8*t >= G))
                good &= (f < lo) | (f > hi) | keep
        row.append(int.from_bytes(np.packbits(good,bitorder="little"),"little"))
    M.append(row)

# A threshold equal to m is assigned to the last parameter bin:
# equality of bins was treated as ambiguous, so this is conservative.
# Slab p means d/m in [p/T,(p+1)/T). For s in [i/T,(i+1)/T),
# the phase of j*x mod N is j*s-c*d/m mod 1, c=floor(j*x/N).
def mask(i,p,j,c,r):
    scale = T//G
    lo = (j*i-c*(p+1))//scale
    hi = (j*(i+1)-c*p-1)//scale
    a = M[lo%G][r]
    for w in range(lo+1,hi+1):
        a &= M[w%G][r]
    return a

widths = (16,12,8,6,4,3,2,1)
miss = dict.fromkeys(widths,0)
for p in range(T):
    strips = []
    for c,e in [(0,0),(0,1),(1,1),(1,2)]:
        for r in range(3):
            strip = [mask(i,p,1,0,r) & mask(i,p,2,c,(2*r-c)%3)
                     & mask(i,p,3,e,(-e)%3) for i in range(T)]
            strips.append(strip + strip[:max(widths)])
    for width in widths:
        live = full
        for strip in strips:
            for i in range(T):
                a = strip[i]
                for j in range(1,width):
                    a &= strip[i+j]
                live &= ~a
            if not live:
                break
        miss[width] += live.bit_count()
        if not live:
            break  # This slab is certified at all narrower widths too.
print("slab/box combinations:", T*len(b))
print("width in units of 1/96 -> unresolved slab/boxes:", miss)
W = next((w for w in widths if miss[w]==0),None)
if W:
    H = (T+W-1)//W
    print("uniform certified width:",W,"/ 96; Dirichlet denominator cap:",H)
    # Among H+1 points j*3d/m two are within 1/(H+1).
    # If their denominator q gives |3qd-lm| >= 7q, taking steps of q
    # inside each wrap/row progression covers the circle with gaps <= W/T.
    # This holds once 7*(m/6-2-q) >= m, or m >= 42*(q+2).
    # Enumerate all remaining units by exact integer intervals.
    for k in (2,3,4,5,6):
        N = 2**(6*k+2)
        m = (N-1)//3
        assert m >= 42*(H+2)
        left = set()
        for q in range(1,H+1):
            for ell in range(3*q+1):
                mid = ell*m//(3*q)
                for d in range(max(1,mid-3),min(m,mid+4)):
                    if abs(3*q*d-ell*m)<7*q and gcd(d,m)==1:
                        left.add(d)
        print("k,m,exceptional units:",k,m,len(left),
              "first 10:",sorted(left)[:10])
```
