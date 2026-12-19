```python
from math import comb
import numpy as np

# The unique exceptional heavy lift, with the 7->6 drop at parity point 1.
# Count indexed subsequences restricted to unions of fixed disjoint
# packets of eight identical terms. Two packets from one light type suffice
# if either the length-8 or length-40 packet count is positive.
G = [(1,0,0,0,0), (0,1,0,0,0), (1,7,0,0,0),
     (0,0,1,0,0), (1,0,7,0,0), (0,7,7,0,6),
     (1,1,1,0,2), (0,0,0,1,0), (0,0,0,0,0)]
caps = (6,7,7,7,7,7,7,7,5)
assert sum(caps) + 2 == 62  # all counts fit exactly in uint64
D = np.zeros((41,) + (8,)*5, dtype=np.uint64)
D[(0,)*6] = 1
for g, m in zip(G, caps):
    old = D.copy()
    for c in range(1, m+1):
        D[c:] += np.uint64(comb(m,c)) * np.roll(
            old[:-c], tuple(c*x for x in g), axis=(1,2,3,4,5))
for j in range(41):
    assert int(D[j].sum()) == comb(sum(caps),j)

L = np.indices((8,)*5).reshape(5,-1)
def counts(j, light_packets):
    return sum(np.uint64(comb(light_packets,c)) *
               D[(j-c,) + tuple((-c*L) % 8)]
               for c in range(light_packets+1))

print("heavy-only indexed packet counts at lengths 8 and 40:",
      int(D[(8,)+(0,)*5]), int(D[(40,)+(0,)*5]))
for m in (1,2):
    a, b = counts(8,m), counts(40,m)
    print("available light packets:", m,
          "label counts [neither, 64 only, 320 only, both]:",
          np.bincount((a>0).astype(int) + 2*(b>0).astype(int), minlength=4).tolist())
    i = int(np.argmin(a+b))
    print("minimum indexed packet count N64+N320:", int(a[i]+b[i]),
          "attained at light label", L[:,i].tolist(),
          "with counts", int(a[i]), int(b[i]))
```
