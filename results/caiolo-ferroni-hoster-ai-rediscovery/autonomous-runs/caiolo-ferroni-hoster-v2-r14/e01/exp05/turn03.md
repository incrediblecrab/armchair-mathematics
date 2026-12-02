```python
from functools import cache
from itertools import product
from math import prod, comb
import numpy as np

# Certify the asymmetric family as well. A,B are the dimensions outside
# the intersection, C is its dimension. Each is either 1,2,3,4 or >=5.
types = sorted((t for t in product(range(6), repeat=3) if 1 <= sum(t) <= 5),
               key=sum)
stable = [s for s in range(16) if not s & (s << 1)]
weight = [tuple(sum((-1)**(5-i-m.bit_count()) for s in stable
                    if not s & m and s.bit_count() == i) for i in range(3))
          for m in range(32)]

def sample(q):
    @cache
    def G(n,d):
        if not 0 <= d <= n:
            return 0
        if d == 0 or d == n:
            return 1
        return G(n-1,d) + q**(n-d)*G(n-1,d-1)

    ends = {}
    z = [q**d for d in range(1,5)] + [q**5+i for i in range(11)]
    P = np.array([[prod(v-q**j for j in range(d)) for d in range(6)]
                  for v in z], dtype=object)
    M = np.zeros((3,len(z),6,6), dtype=object)
    den = q**10 * prod(q**j-1 for j in range(1,6))
    for A,B,C in types:
        r = A+B+C
        bit = 1 << (r-1)
        f = {bit: 1}
        for (u,v,k), fb in ends.items():
            if u>A or v>B or k>C or u+v+k>=r:
                continue
            n = G(A,u)*G(B,v)*G(C,k)*q**((C-k)*(u+v))
            for m, a in fb.items():
                f[bit|m] = f.get(bit|m,0) + n*a
        ends[A,B,C] = f
        w = [sum(a*weight[m][i] for m,a in f.items()) for i in range(3)]
        factor = (q**(10-comb(r,2)+A*B)*G(r,C)*G(r-C,A)
                  *prod(q**j-1 for j in range(r+1,6)))
        for j,s in enumerate(z):
            v = factor*P[j,C]*s**(A+B)
            for i in range(3):
                M[i,j,A,B] += v*w[i]
    g = P @ M @ P.T
    for i in range(3):
        g[i] += den*weight[0][i]
    if q == 2:
        assert tuple(g[:,2,2,2]) == tuple(den*a for a in
                                         (15777792,181407424,175440632))
    return g[1]**2 - 4*g[0]*g[2]

def forward_coeffs(data, axis, start):
    a = np.moveaxis(data,axis,0)
    work = a[start:].copy()
    for i in range(len(work)):
        a[start+i] = work[0]
        work = work[1:]-work[:-1]

# In each dimension variable z=q^d, gamma has degree <=5.
# In q, local chain counts in rank r have degree <=binom(r,2):
# they count a subset of the flags in an r-dimensional ambient space.
# Include the degree of the cleared top multiplicity at z=q^d (d<5)
# or z=q^5+t, with t fixed, to bound the interpolation degree in q.
degree = 2*max([25]+[
    (10-comb(r,2)+a*b) + c*(r-c)+a*b
    + sum(range(r+1,6)) + 5*(r+a+b) + comb(r,2)
    for a,b,c in types for r in [a+b+c]])
N = degree+2
data = np.empty((N,15,15,15),dtype=object)
for j in range(N):
    d = sample(2+j)
    # First four entries on an axis are separate fixed-dimension cases;
    # next eleven are evaluation nodes for t=q^dimension-q^5.
    for axis in (0,1,2):
        forward_coeffs(d,axis,4)
    data[j] = d
forward_coeffs(data,0,0)
assert not np.any(data[-1])
print("cleared D q-degree bound",degree,"extra difference identically zero")

def sl(d):
    return slice(d-1,d) if d<5 else slice(4,15)

bad, good = [], []
negative = nonzero = 0
smallest_base = None
for c,a,b in product(range(1,6),repeat=3):
    if b<a or a+b+c<6:
        continue
    block = data[:,sl(c),sl(a),sl(b)]
    base = block[0,0,0,0]
    assert base>0
    smallest_base = base if smallest_base is None else min(smallest_base,base)
    neg = np.count_nonzero(block<0)
    negative += neg
    nonzero += np.count_nonzero(block)
    if neg:
        bad.append(((a,b,c),neg))
    else:
        good.append((a,b,c))
print("dimension regions certified",len(good),"uncertified",len(bad),
      "nonzero Newton coefficients",nonzero,"negative",negative,
      "least base",smallest_base)
print("uncertified regions (5 means >=5):",bad)
```
