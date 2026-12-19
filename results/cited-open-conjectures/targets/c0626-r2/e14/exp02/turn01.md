```python
from itertools import product
from math import comb, prod

def count(d, L):
    q = 2*d
    h = q-1
    caps = (d-1, d-1, d-1, 4)
    heavy = [comb(h, i) for i in range(h+1)]
    light = [[comb(c, i) for i in range(c+1)] for c in caps]
    profiles = indexed = 0
    best = None
    for y in product(*(range(c+1) for c in caps)):
        u,v,w,s = y
        H = L-sum(y)
        if not 0 <= H <= 4*h:
            continue
        X,Y,Z = u+s,v+s,u+v+w+3*s
        lo,hi = max(0,H-2*h),min(2*h,H)
        offsetA,offsetB = v+s+2*X,w+s+2*Y
        weight = prod(light[i][y[i]] for i in range(4))
        for a in range(lo+(-lo-offsetA)%q, hi+1, q):
            for b in range(lo+(-lo-offsetB)%q, hi+1, q):
                # a,b are the two heavy margins; r is the fourth heavy count.
                lower = max(0,a-h,b-h,a+b-H)
                upper = min(h,a,b,h+a+b-H)
                for r in range(lower+(-Z-s-lower)%d, upper+1, d):
                    z = (H-a-b+r,a-r,b-r,r)
                    assert sum(z)+sum(y)==L and (a+offsetA)%q==(b+offsetB)%q==(r+s+Z)%d==0
                    profiles += 1
                    indexed += weight*prod(heavy[i] for i in z)
                    key = (sum(y),s,y,z)
                    if best is None or key < best:
                        best = key
    return profiles,indexed,best

for d in (8,16,32):
    for L in (2*d,6*d):
        profiles,indexed,best = count(d,L)
        print(f"d={d} L={L} profiles={profiles} N={indexed} sparsest(sum_light,light4,y,heavy)={best}",flush=True)
```
