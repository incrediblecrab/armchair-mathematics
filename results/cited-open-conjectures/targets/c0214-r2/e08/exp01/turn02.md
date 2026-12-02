```python
from math import comb
from fractions import Fraction
import numpy as np
from sympy import Matrix

# Look for a nonnegative transfer rule for the subset partition:
# after fixing a prefix of (mu,beta) bits, which distinct suffix
# functions remain? Keep the coefficients exact at x=1/2.
def half_table(b):
    n = 1 << b
    w = np.zeros((n,n), dtype=np.int64)
    s = np.zeros_like(w)
    t = np.array([a ^ (1 << (a.bit_length()-1)) if a else 0 for a in range(n)])
    for k in range(2*b+1):
        for j in range(b):
            m = 1 << j
            v = w.reshape(n,-1,2*m)
            v[:,:,m] -= v[:,:,0]
            for r in range(j):
                h = 1 << r
                v[:,:,m:m+h] -= v[:,:,h:2*h]
        for j in range(b):
            m = 1 << j
            v = w.reshape(-1,2*m,n)
            v[:,0,:] += v[:,m,:]
            for r in range(j):
                h = 1 << r
                v[:,h:2*h,:] += v[:,m:m+h,:]
        w *= -1
        w[np.arange(n),t] += comb(2*b+1,k)
        s += w
    return s

p, r = 4, 3
s = half_table(p+r)
m = 1 << r
groups = {}
for a in range(1<<p):
    for c in range(1<<p):
        word = ''.join('0+-1'[2*((a>>i)&1)+((c>>i)&1)] for i in reversed(range(p)))
        block = s[a*m:(a+1)*m,c*m:(c+1)*m].ravel()
        if not block.any():
            continue
        scale = int(np.gcd.reduce(block))
        key = tuple(map(int,block//scale))
        groups.setdefault(key,[]).append((word,scale))
print("nonproportional nonzero suffix functions:",len(groups))
keys = list(groups)
basis = Matrix(keys).T.rref()[1]
print("rank; prefix representatives in a basis:",len(basis), [groups[keys[i]][0] for i in basis])
for i,g in enumerate(groups.values()):
    print(i,g[:4], "class size",len(g))
```

