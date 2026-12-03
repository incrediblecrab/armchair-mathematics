```python
import numpy as np
from math import comb
from fractions import Fraction

# Condition on the numbers a,b of positive signs in the first row and column
# off (0,0). Permute the other rows and columns to canonical representatives.
for k in range(2, 6):
    m = k - 1
    ids = np.arange(1 << (m*m), dtype=np.int64)
    X = (2*((ids[:, None] >> np.arange(m*m)) & 1)-1).reshape(-1,m,m)
    R = X.sum(axis=2)
    S = X.sum(axis=1)
    delta = np.zeros(2*k**3+2, dtype=np.int64)
    energy_hist = np.zeros(2*k**3+1, dtype=np.int64)
    for a in range(k):
        for b in range(k):
            row = np.where(np.arange(m)<a, 1, -1)
            col = np.where(np.arange(m)<b, 1, -1)
            A, B = 2*a-m, 2*b-m
            U = ((R+col)**2).sum(axis=1) + ((S+row)**2).sum(axis=1)
            em = U+(A-1)**2+(B-1)**2
            ep = U+(A+1)**2+(B+1)**2
            weight = comb(m,a)*comb(m,b)
            for e in [em,ep]:
                energy_hist += weight*np.bincount(e,minlength=len(energy_hist))
            for e,s in [(np.minimum(em,ep),1),(np.maximum(em,ep),-1)]:
                delta += s*weight*np.bincount(e+1,minlength=len(delta))
    num = np.cumsum(delta)
    den = 1 << (k*k-1)
    assert sum(map(int,energy_hist)) == 2*den
    assert sum((h-2*k*k)**2*int(v) for h,v in enumerate(energy_hist)) == 2*den*4*k*k*(k-1)
    best = int(num.max())
    print(k, "max p =", Fraction(best,den), "first maximizing t =", int(num.argmax()),
          "ratio =", Fraction(k*best,2*den))
```
