```python
from fractions import Fraction as F
from itertools import product
from math import gcd
import numpy as np

def enumerate_su3(q):
    Q = q*q
    if q == 3:  # F_9 = F_3[i], i^2 = -1
        def add(a, b):
            return (a%3 + b%3)%3 + 3*((a//3 + b//3)%3)
        def mul(a, b):
            return (a%3*(b%3) - (a//3)*(b//3))%3 + 3*((a%3*(b//3) + (a//3)*(b%3))%3)
    else:
        modulus = {2: 0b111, 4: 0b10011}[q]
        def add(a, b):
            return a ^ b
        def mul(a, b):
            v = 0
            while b:
                if b & 1:
                    v ^= a
                b >>= 1
                a <<= 1
                if a & Q:
                    a ^= modulus
            return v
    A = np.array([[add(a,b) for b in range(Q)] for a in range(Q)])
    M = np.array([[mul(a,b) for b in range(Q)] for a in range(Q)])
    neg = np.argmax(A == 0, axis=1)
    sub = A[:,neg]
    bar = np.arange(Q)
    for _ in range(q-1):
        bar = M[bar, np.arange(Q)]
    V = np.array(list(product(range(Q), repeat=3)))
    norms = M[V,bar[V]]
    norms = A[A[norms[:,0],norms[:,1]],norms[:,2]]
    unit = V[norms == 1]
    piv = np.argmax(V != 0, axis=1)
    lines = V[(norms == 0) & (V[np.arange(len(V)),piv] == 1)]
    piv = np.argmax(lines != 0, axis=1)
    L = len(lines)
    assert L == q**3+1

    def dots(X,Y):
        terms = [M[X[:,i,None],Y[None,:,i]] for i in range(3)]
        return A[A[terms[0],terms[1]],terms[2]]
    def ids(X):
        return (X[...,0]*Q + X[...,1])*Q + X[...,2]

    vals = dots(V,lines)
    hist = np.zeros(L+1, dtype=np.int64)
    for x in unit:
        y = unit[dots(bar[x][None,:],unit)[0] == 0]
        # With x,y as the first two orthonormal rows, conjugate(x cross y)
        # is the unique last row making the determinant one.
        z = np.stack([bar[sub[M[x[i],y[:,j]], M[x[j],y[:,i]]]]
                      for i,j in ((1,2),(2,0),(0,1))],axis=1)
        sx, sy, sz = vals[ids(x)], vals[ids(y)], vals[ids(z)]
        lam = np.where(piv == 0, sx, np.where(piv == 1, sy, sz))
        fixed = ((sx == M[lam,lines[:,0]]) & (sy == M[lam,lines[:,1]])
                 & (sz == M[lam,lines[:,2]]))
        hist += np.bincount(fixed.sum(axis=1), minlength=L+1)

    size = int(hist.sum())
    center = gcd(3,q+1)
    assert size == q**3*(q*q-1)*(q**3+1)
    assert int(hist @ np.arange(L+1)) == size  # one orbit
    assert hist[-1] == center and np.all(hist % center == 0)
    print("PSU_3(%d): degree, order, histogram {fixed lines: elements}, delta:" % q,
          L, size//center, {i:int(t)//center for i,t in enumerate(hist) if t},
          F(int(hist[0]),size))

for q in (2,3,4):
    enumerate_su3(q)

# For R=3/2 and j>=2, the log correction at degree j is bounded
# in R-weighted absolute value by (3*(1/2)^j + 4*(3/4)^j)/j.
x, y = F(1,2), F(3,4)
log_bound = (3*x*x/(1-x) + 4*y*y/(1-y))/2
assert log_bound < 6
tail = 5 * 3**6 * F(2,3)**41  # q<=4, so sum of totient weights <=5
lower = F(435976,10**6) - tail
print("log norm upper bound:", log_bound, "tail:", tail,
      "uniform n>40 lower bound for q=2,3,4:", lower,
      "excess over 39/112:", lower-F(39,112))
print("q>=5 unique-fixed-line bound, excess over 39/112:", F(3,8)-F(39,112))
```
