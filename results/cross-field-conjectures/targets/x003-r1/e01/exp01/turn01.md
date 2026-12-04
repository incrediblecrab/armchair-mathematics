```python
from fractions import Fraction
from functools import lru_cache
import numpy as np
from sympy import integer_nthroot, primerange

def cap(det):
    return int(integer_nthroot(108 * det // 19, 3)[0])

def rho(x, m):
    r = x % m
    return np.minimum(r, m - r)

def dual(m, a, b):
    # j > cap(m*m) cannot minimize: its first coordinate alone is too long.
    j = np.arange(1, min(m // 2, cap(m*m)) + 1, dtype=np.int32)
    e = np.minimum(m, (j + rho(a[:, None]*j, m) + rho(b[:, None]*j, m)).min(axis=1))
    assert np.all(e <= cap(m*m))
    return e

@lru_cache(None)
def diamond(D):
    yz = [(y, z) for y in range(D+1) for z in range(y-D, D-y+1)
          if y or z > 0]
    return np.array(yz, dtype=np.int32).T

def primal(m, a, b):
    # For each (y,z) up to overall sign, use the shortest admissible x.
    D = cap(m)
    y, z = diamond(D)
    d = np.minimum(m, (np.abs(y) + np.abs(z) +
                        rho(a[:, None]*y + b[:, None]*z, m)).min(axis=1))
    assert np.all(d <= D)
    return d

def certificate(m, a, b, d, e):
    def centered(x):
        return (x + m//2) % m - m//2
    P = [(x,y,z) for x in range(-d,d+1) for y in range(-d,d+1)
         for z in range(-d+abs(x)+abs(y), d-abs(x)-abs(y)+1)
         if (x or y or z) and (x+a*y+b*z) % m == 0]
    Q = [(m,(m,0,0),0)]
    for j in range(1, m//2+1):
        v = tuple(centered(j*t) for t in (1,a,b))
        Q.append((sum(map(abs,v)),v,j))
    assert min(sum(map(abs,v)) for v in P) == d and min(Q)[0] == e
    print("CERT (m,a,b,d,e)", (m,a,b,d,e), "product", Fraction(d*e,m),
          "primal ball nonzero hits", P, "scaled-dual minimum (length,vector,j)", min(Q),
          flush=True)

m = 101
A, B = np.indices((m,m), dtype=np.int32).reshape(2,-1)
E, D = [], []
for k in range(0, len(A), 128):
    a, b = A[k:k+128], B[k:k+128]
    E.extend(dual(m,a,b))
    D.extend(primal(m,a,b))
E, D = np.array(E), np.array(D)
print("101 ordered pairs", len(D), "e>=38", int(sum(E>=38)),
      "d>=8", int(sum(D>=8)), "both", int(sum((D>=8)&(E>=38))),
      "max e at each attained d", {int(s):int(max(E[D==s])) for s in np.unique(D)})
i = int(np.argmax(D*E))
certificate(m, int(A[i]), int(B[i]), int(D[i]), int(E[i]))

def quadratic(lo, hi):
    tested = retained = ties = wins = 0
    best = below = None
    for p in primerange(lo, hi+1):
        m = 2*int(p)
        # a and -a are equivalent by reflecting coordinate 2; b=a^2 is unchanged.
        aa = np.arange(1,p+1,2,dtype=np.int32)
        dcap = cap(m) // 2 * 2  # the congruence forces even primal norm
        tested += len(aa)
        for k in range(0,len(aa),128):
            a = aa[k:k+128]
            b = a*a % m
            e = dual(m,a,b)
            keep = 10*dcap*e >= 29*m
            if not keep.any():
                continue
            a,b,e = a[keep],b[keep],e[keep]
            retained += len(a)
            d = primal(m,a,b)
            for i in np.flatnonzero(10*d*e >= 29*m):
                rec = (m,int(a[i]),int(b[i]),int(d[i]),int(e[i]))
                q = Fraction(rec[3]*rec[4],m)
                if best is None or q > best[0]:
                    best = (q,rec)
                if q < 3 and (below is None or q > below[0]):
                    below = (q,rec)
                ties += q == 3
                if q > 3:
                    wins += 1
                    if wins <= 2:
                        certificate(*rec)
    print("quadratic prime interval", (lo,hi), "sign representatives", tested,
          "retained by 29/10 upper-bound screen", retained, "equal 3", ties,
          "above 3", wins, "best >=29/10", best, "best in [29/10,3)", below, flush=True)

for lo,hi in [(2,250),(251,1000),(1001,2500),(2501,5000)]:
    quadratic(lo,hi)
```
