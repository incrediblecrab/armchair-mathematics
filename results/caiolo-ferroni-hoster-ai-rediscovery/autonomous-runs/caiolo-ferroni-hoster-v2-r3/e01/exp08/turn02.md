```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb, prod
import numpy as np

N = ({1,2,3}, {3,4,5}, {5,6,7}, {2,4,7})
cuts = [(len(set().union(*(N[i] for i in range(4) if m >> i & 1))),
         tuple(i for i in range(4) if not (m >> i & 1))) for m in range(16)]

@cache
def rank(u):
    return min(k + sum(u[i] for i in J) for k,J in cuts)

flat = sorted((u for u in product(range(4), repeat=4)
               if all(rank(u[:i]+(s+1,)+u[i+1:]) > rank(u)
                      for i,s in enumerate(u) if s < 3)),
              key=lambda u: (rank(u),u))
r = list(map(rank,flat))
succ = [[(j,r[j]-r[i],tuple((k,s,t) for k,(s,t) in enumerate(zip(u,v))
                              if s<t<3))
         for j,v in enumerate(flat) if r[j]>r[i] and all(s<=t for s,t in zip(u,v))]
        for i,u in enumerate(flat)]

# Z is the extension-count matrix. Set A=Z^sgn, B=(Z^rev)^sgn.
# The dual kernel is B^{-1}A, so ((xB-A)/(x-1)) H* = B.
# Solve just the top column; the (u,v) multiplier on the left is
# Z_uv (-1)^d (1+x+...+x^d). This does not use the flag transform.
def direct(n):
    h = [None]*len(flat)
    for i in reversed(range(len(flat))):
        k = 7-r[i]
        p = [0]*k + [(-1)**k]
        for j,d,changes in succ[i]:
            w = (-1)**d * prod(comb(n[l]-s,t-s) for l,s,t in changes)
            for a,c in enumerate(h[j]):
                wc = w*c
                for b in range(d+1):
                    p[a+b] -= wc
        if k:
            assert p.pop() == 0 and p == p[::-1]
        h[i] = p
    return h[0]

P = np.empty((3,3,3,3,7),dtype=object)
for e in np.ndindex((3,)*4):
    P[e] = direct(tuple(4+s for s in e))
assert tuple(P[0,0,0,0]) == (3393,246690,1952698,3700808,1952698,246690,3393)
for axis in range(4):
    v = np.moveaxis(P,axis,0)
    a,b,c = v.copy()
    v[0],v[1],v[2] = 2*a,4*b-3*a-c,c-2*b+a
rows = [tuple(map(int,P[e])) for e in np.ndindex((3,)*4)]

# Try to certify three roots directly in (-1,0) by fixed rational
# separator points, then use reciprocity for the three roots below -1.
def stats(x):
    p,q = x.numerator,x.denominator
    vals = [sum(c*p**j*q**(6-j) for j,c in enumerate(row)) for row in rows]
    return (vals[0],sum(v<0 for v in vals),sum(v==0 for v in vals),
            sum(v>0 for v in vals),min(abs(v) for v in vals if v))

for x in [Fraction(-1),Fraction(-1,2),Fraction(-1,3),Fraction(-1,4),
          Fraction(-1,8),Fraction(-1,10),Fraction(-1,16),Fraction(0)]:
    print("x; coefficients of 16*q^6*H(x): constant, #negative, #zero, #positive, min |nonzero|:",
          x,stats(x))

points = sorted({Fraction(-p,q) for q in range(2,41) for p in range(1,q)},
                key=lambda x:(x.denominator,abs(x.numerator)))
positive,negative = [],[]
for x in points:
    c,neg,z,pos,m = stats(x)
    if c>0 and not neg: positive.append(x)
    if c<0 and not pos: negative.append(x)
pair = next(((x,y) for x in positive for y in negative if x<y),None)
print("family-wide four sign checkpoints:",
      [(x,stats(x)) for x in (Fraction(-1),*pair,Fraction(0))] if pair else None)
```
