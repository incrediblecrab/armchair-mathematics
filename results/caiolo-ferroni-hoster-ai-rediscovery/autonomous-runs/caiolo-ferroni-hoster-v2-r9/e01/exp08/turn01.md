```python
from math import comb, factorial
from functools import cache
from itertools import product
import numpy as np

# Z(z)[s,t] = z^rank(s,t). The reversed, sign-twisted kernel is
# K = Z(-x)^(-1) Z(-1). Thus H* = T^(-1) Z(-x), where
# T = (x Z(-x) - Z(-1))/(x-1), so T[s,t] = (-1)^d [d+1]_x.
# Only coefficients through x^2 are needed for a palindromic quintic.
def bracket(v, length):
    a,b,c = v
    return (a, b + (length >= 2)*a, c + (length >= 2)*b + (length >= 3)*a)

supports = [(i,s-i) for s in range(6) for i in range(s+1)]
types = sorted([(i+j,i,j,0) for i,j in supports] +
               [(i+j+1,i,j,1) for i,j in supports if 1 <= i+j <= 4])

@cache
def weights(q):
    F = {}
    W = {s:[0,0,0] for s in supports}
    for R,k,l,B in types:
        if R == 0:
            f = (1,0,0)
        else:
            acc = [0,0,0]
            for (r,i,j,b),v in F.items():
                if r >= R or i > k or j > l or b > B:
                    continue
                # Number of lower flats of this type in one fixed upper flat.
                count = comb(k,i)*comb(l,j)
                if B and not b:
                    count *= 2**i * q**j
                d = R-r
                w = (-1)**(d+1)*count
                for h,y in enumerate(bracket(v,d+1)):
                    acc[h] += w*y
            f = tuple(acc)
        F[R,k,l,B] = f
        # Combine the proper-flat terms of T^(-1)Z(-x) with the
        # recurrence for T^(-1)[bottom,top]. Top rank is exactly six.
        d = 6-R
        w = (-1)**(d+1) * (1 if B else 2**k*q**l)
        for h,y in enumerate(bracket(f,d)):
            W[k,l][h] += w*y
    return W

@cache
def gamma(m,n,q):
    h = [0,0,0]
    for (i,j),v in weights(q).items():
        w = comb(m,i)*comb(n,j)
        for k in range(3):
            h[k] += w*v[k]
    a = h[0]
    b = h[1]-5*a
    return a,b,h[2]-10*a-3*b

def D(m,n,q):
    a,b,c = gamma(m,n,q)
    return b*b-4*a*c

# D has total degree <=10 in (m,n) and degree <=10 in q.
# Use ordinary powers of q-3, so positivity excludes even real
# negative-discriminant intervals for q>=3, not just integer hits.
L = factorial(10)
fall = [1]
convert = []
for k in range(11):
    convert.append([z*(L//factorial(k)) for z in fall] + [0]*(10-k))
    fall = [x-k*y for x,y in zip([0]+fall,fall+[0])]

@cache
def qpoly(m,n):
    row = [D(m,n,q) for q in range(3,14)]
    out = [0]*11
    for basis in convert:
        for i,v in enumerate(basis):
            out[i] += row[0]*v
        row = [b-a for a,b in zip(row,row[1:])]
    assert all(v % L == 0 for v in out)
    out = tuple(v//L for v in out)
    assert sum(v*16**i for i,v in enumerate(out)) == D(m,n,19)
    return out

print("boundary samples (m,n,q), gamma, D")
for m in range(1,6):
    p = m,6-m,3
    print(p,gamma(*p),D(*p))

# Each allowed integer pair lies in at least one of these five orthants.
# Entries tested are [z^k] Delta_m^i Delta_n^j D(m0,n0,3+z).
for m0 in range(1,6):
    n0 = 6-m0
    grid = np.array([[qpoly(m0+i,n0+j) for j in range(11)]
                     for i in range(11)],dtype=object)
    neg = []
    pos = []
    zero = 0
    for i in range(11):
        slab = np.diff(grid,n=i,axis=0)[0]
        for j in range(11-i):
            coeff = np.diff(slab,n=j,axis=0)[0]
            for k,v in enumerate(coeff):
                if v < 0:
                    neg.append((v,i,j,k))
                elif v > 0:
                    pos.append(v)
                else:
                    zero += 1
    print("base", (m0,n0), "positive/zero/negative", (len(pos),zero,len(neg)),
          "smallest positive", min(pos), "worst negative", min(neg,default=None))
    print("D(base,3+z), ascending:", qpoly(m0,n0))

hits = [(m,n,q,D(m,n,q)) for m,n,q in product(range(1,17),range(1,17),range(3,21))
        if m+n >= 6 and D(m,n,q)<0]
print("integer grid hits:",len(hits),hits[:5])
```
