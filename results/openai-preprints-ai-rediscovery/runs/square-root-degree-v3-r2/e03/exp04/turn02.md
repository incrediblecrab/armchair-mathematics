```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F

def original(a,b,y):
    v = (b,)+y
    B = [v[i:i+3] for i in (0,3,6)]
    flip = any(all(t == -a for t in B[i]) and len(set(B[(i+1)%3])) == 2
               for i in range(3))
    return -a if flip else a

cube = list(product((1,-1), repeat=8))
m = {y:F(sum(original(a,b,y) for a,b in product((1,-1),repeat=2)),4) for y in cube}
for k in (3,4):
    candidates = []
    for I in combinations(range(8),k):
        J = sorted(set(range(8))-set(I))
        for z in product((1,-1),repeat=len(J)):
            rows = [y for y in cube if tuple(y[i] for i in J)==z]
            hist = Counter(abs(m[y]) for y in rows)
            if hist[F(1,2)]%2:
                candidates.append((len(rows)-hist[1],sum(t<0 for t in z),I,z,hist))
    if candidates:
        _,_,I,z,hist = min(candidates,key=lambda v:v[:4])
        J = sorted(set(range(8))-set(I))
        print("degree witness", k, "free", I, "fixed", list(zip(J,z)), "counts",hist)
        print("nonconstant corners:",
              [(tuple(y[i] for i in I),m[y]) for y in cube
               if tuple(y[i] for i in J)==z and abs(m[y])!=1])
    else:
        print("no parity witness of order",k)

# Exact fixed mean degree, via its Walsh transform.
import math
mhat = {I:sum(v*math.prod(y[i] for i in I) for y,v in m.items())/256
        for k in range(9) for I in combinations(range(8),k)}
print("mean support by degree:", Counter(len(I) for I,v in mhat.items() if v))
print("one top term:", next((I,v) for I,v in mhat.items() if len(I)==5 and v))
```
