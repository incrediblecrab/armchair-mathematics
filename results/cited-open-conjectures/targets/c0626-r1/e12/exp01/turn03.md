```python
from itertools import product
from collections import Counter

V = tuple(range(25))
E,F = 5,1
def neg(b):
    return 5*(-(b//5)%5)+(-b%5)
def enc(t,b):
    return 25*t+b

# Each bit is an attainable (number of pairs mod 5, spatial sum).
full = (1<<125)-1
def rotator(step, digit, delta):
    delta %= 5
    lo = sum(1<<i for i in range(125) if (i//step)%5 < 5-delta)
    hi = full ^ lo
    return (lo,step*delta,hi,step*(5-delta))
shift = {b:[rotator(step,0,d) for step,d in ((1,b%5),(5,b//5),(25,1)) if d]
         for b in V}
inv = [1<<enc(4,neg(b)) for b in V]
def extend(r,b):
    if r & inv[b]: return 0
    z=r
    for lm,ls,hm,hs in shift[b]:
        z=((z&lm)<<ls)|((z&hm)>>hs)
    return r|z

def affine_dim(B):
    if not B: return -1
    if len(B)==1: return 0
    a,b=B[:2]
    dx,dy=b//5-a//5,b%5-a%5
    return 1+int(any((dx*(c%5-a%5)-dy*(c//5-a//5))%5 for c in B[2:]))

stats=Counter()
ex={}
def census(r,terms,k,remaining,caps,points):
    if k==0:
        holes=tuple(q for q in V if not (r>>enc(3,neg(q)))&1)
        key=(len(holes),affine_dim(holes))
        stats[key]+=1
        ex.setdefault(key,(tuple(terms),holes))
        return
    for j in range(remaining,len(points)):
        b=points[j]
        z=r
        for a in range(1,min(k,caps[j])+1):
            z=extend(z,b)
            if not z: break
            terms.append((b,a))
            census(z,terms,k-a,j+1,caps,points)
            terms.pop()

# Eleven zero-free pair tags cannot have collinear sites: D(C5^2)=9.
# Normalize a most frequent site to 0, a most frequent other site to E,
# and a most frequent off-axis site to F. Ties intentionally overlap.
points=[b for b in V if b not in (0,E,F)]
for a in range(1,5):
    for b in range(1,a+1):
        for c in range(1,b+1):
            if a+b+c>11: continue
            terms=[(0,a),(E,b),(F,c)]
            r=1
            for site,n in terms:
                for _ in range(n):
                    r=extend(r,site)
                    assert r
            caps=[b if u%5==0 else c for u in points]
            census(r,terms,11-a-b-c,0,caps,points)
print("29-term base: normalized intact-zero-free pair histograms, counted with normalization ties")
print("(number of missing quadruple sums, affine dimension):",sorted(stats.items()))
for k in sorted(ex):
    print(k,ex[k])
```
