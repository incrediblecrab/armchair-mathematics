```python
from math import comb
from fractions import Fraction as Q
from collections import Counter

def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0

# 2^m times the coefficient on q specified coordinates of the threshold
# that is positive iff the number of positive peripherals is at least j.
def threshold(m, j, q):
    if q == 0:
        return 2**m - 2*sum(C(m,t) for t in range(j))
    return 2*sum((-1)**(q-1-t)*C(q-1,t)*C(m-q,j-1-t) for t in range(q))

for m in range(14, 41, 2):
    H = [[threshold(m,j,q) for q in range(m+1)] for j in range(m//2+1)]
    hist, unresolved, worst = Counter(), [], (Q(0), None)
    for l in range(1, m//2+1):
        for k in range(l):
            def num(q,z,w):
                return H[k][q]+(-1)**w*H[l][q] if (q+z+w)%2 else 0
            den = 2**(m+1)
            x,z,w = (Q(abs(num(*i)), den) for i in [(1,0,0),(0,1,0),(0,0,1)])
            J = {(a,b):max((q for q in range(m+1) if num(q,a,b)), default=-1)
                 for a in range(2) for b in range(2)}
            assert J[1,0] == J[0,1] == m
            j = J[1,1]
            hist[j] += 1
            if j <= 0:
                unresolved.append((k,l))
                continue
            # One supported row type suffices if this squared CS bound is <= 1.
            bound = z*z+w*w+(m*x)**2/j
            worst = max(worst, (bound,(k,l)), key=lambda a:a[0])
            if bound > 1:
                unresolved.append((k,l))
    print(m, "J_zw:", dict(hist), "worst:", worst, "unresolved:", unresolved)
```
