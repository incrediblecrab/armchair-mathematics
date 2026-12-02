```python
from math import gcd, isqrt
from fractions import Fraction

W = 56

def F(h, k, r):
    return (Fraction(h, k) - k*r)**2 / 4

# Reconcile the regenerated count with the log. At zero anchor,
# hit indices are exactly d*j^2 for squarefree d. The first pair
# is (0,h); the shortest possible span needs two other positive hits.
zero_anchors = zero_windows = 0
for d in range(1, W//9 + 1):
    if any(d % (p*p) == 0 for p in range(2, isqrt(d)+1)):
        continue
    count = windows = 0
    for j in range(1, isqrt(W//d)+1):
        h = d*j*j
        u,v = [n for n in range(1,5) if n != j][:2]
        t,m = d*u*u,d*(v*v-u*u)
        k,l = j,v-u
        g = gcd(k,l)
        r = Fraction(d*g*g)
        assert F(h,k//g,r) == 0 and F(m,l//g,r) == t*r
        span = max(h,t+m)
        assert span == d*max(3,j)**2
        windows += W+1-span
        count += 1
    print("zero anchor: squarefree class, anchors, windows:",d,count,windows)
    zero_anchors += count
    zero_windows += windows
print("zero-anchor totals:",zero_anchors,zero_windows)
print("positive-anchor models/windows:",21796-zero_anchors,301047-zero_windows)

# Identify the seven maximizing windows from the first run. Indices
# 1,2 and 5,7 in 1+24*i give h=1,t=4,m=2,k=1,l=2,r=6.
r = Fraction(6)
assert 4*F(1,1,r) == 25 and 4*F(2,2,r) == 121 and 4*r == 24
keys = set()
for start in range(-5,2):
    a = 1+24*start
    hits = [i for i in range(57) if a+24*i >= 0 and isqrt(a+24*i)**2 == a+24*i]
    assert all(j-start in hits for j in (1,2,5,7))
    assert len(hits) == 12
    keys.add((Fraction(a,24),hits[0]))
print("distinct certified maximizing benchmark shifts:",len(keys),
      "initial terms:",[1+24*s for s in range(-5,2)])
```
