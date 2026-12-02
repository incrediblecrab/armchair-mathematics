```python
from functools import lru_cache
from math import comb
import numpy as np

# Split the surplus into two nonnegative gaps i,j by inserting a middle
# bit g. With two legal g's, give each weight pq; with only one legal g,
# give it q for g=0 or p for g=1. With neither, require identical suffixes.
# In homogeneous degree 2 these weights become u, 1+u, u+u^2, (1+u)^2.
@lru_cache(None)
def split(r, i, j):
    if r == 0:
        return np.ones((1,1,1), dtype=np.int64)
    m = 1 << (r-1)
    out = np.zeros((2*r+1, 2*m, 2*m), dtype=np.int64)
    for a in range(2):
        for c in range(2):
            B = out[:, a*m:(a+1)*m, c*m:(c+1)*m]
            legal = [(g, i+g-a, j+c-g) for g in range(2)
                     if i+g-a >= 0 and j+c-g >= 0]
            if not legal:
                assert (a,c,i,j) == (1,0,0,0)
                for k in range(2*r+1):
                    np.fill_diagonal(B[k], comb(2*r,k))
            for g, ii, jj in legal:
                V = split(r-1, ii, jj)
                shifts = (1,) if len(legal) == 2 else (g, g+1)
                for k in shifts:
                    B[k:k+2*r-1] += V
    return out

# Check the defining coefficient identity directly, using Z computed
# from diagram containment and *all* entries and powers, including 2b+1.
for b in range(8):
    n = 1 << b
    parts = [tuple(j+1 for j in reversed(range(b)) if s >> j & 1)
             for s in range(n)]
    Z = np.array([[len(x) <= len(y) and all(a <= c for a,c in zip(x,y))
                   for y in parts] for x in parts], dtype=np.int64)
    TZ = Z[[parts.index(x[1:]) for x in parts]]
    W = split(b,0,0)
    zero = np.zeros_like(Z)
    assert 2*n*int(W.max()) + comb(2*b+1,b) < 2**63
    for k in range(2*b+2):
        lhs = (W[k] if k <= 2*b else zero) @ Z + Z @ (W[k-1] if k else zero)
        rhs = comb(2*b+1,k)*TZ
        if not np.array_equal(lhs,rhs):
            i,j = map(int,np.argwhere(lhs != rhs)[0])
            raise AssertionError((b,k,parts[i],parts[j],int(lhs[i,j]),int(rhs[i,j])))
    print("two-gap rule exact: b, matrix entries, coefficients per identity:",
          b,n*n,2*b+2,flush=True)
```
