```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction
from collections import Counter
import numpy as np

N = [{1,2,3}, {3,4,5}, {5,6,7}, {2,4,7}]
cuts = [(len(set().union(*(N[i] for i in range(4) if m >> i & 1))),
         tuple(i for i in range(4) if not (m >> i & 1))) for m in range(16)]

@cache
def rank(u):
    return min(k + sum(u[i] for i in outside) for k, outside in cuts)

# 3 denotes a whole block: only three copies can ever be matched.
types = sorted((u for u in product(range(4), repeat=4)
                if all(rank(u[:i] + (v+1,) + u[i+1:]) > rank(u)
                       for i,v in enumerate(u) if v < 3)),
               key=lambda u: (rank(u), u))
ranks = [rank(u) for u in types]
assert ranks[0] == 0 and ranks[-1] == 7
print("flat types by rank:", sorted(Counter(ranks).items()))

pred = []
for j,v in enumerate(types):
    pred.append([(i, tuple((k,s,t) for k,(s,t) in enumerate(zip(u,v))
                           if s < t < 3))
                 for i,u in enumerate(types[:j]) if all(s <= t for s,t in zip(u,v))])

def gamma(n):
    dp = [{0:1}]
    for j in range(1,len(types)):
        counts = {}
        bit = 0 if ranks[j] == 7 else 1 << (ranks[j]-1)
        for i,changes in pred[j]:
            w = prod(comb(n[k]-s,t-s) for k,s,t in changes)
            for m,f in dp[i].items():
                key = m | bit
                counts[key] = counts.get(key,0) + w*f
        dp.append(counts)
    h = [dp[-1].get(m,0) for m in range(64)]
    for k in range(6):
        for m in range(64):
            if m >> k & 1:
                h[m] -= h[m ^ (1 << k)]
    return tuple(sum(h[63 ^ s] for s in range(32)
                     if not (s & (s << 1)) and s.bit_count() == j)
                 for j in range(4))

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g):
    return tuple(sum(v*comb(6-2*j,k-j) for j,v in enumerate(g)
                     if 0 <= k-j <= 6-2*j) for k in range(7))

grid = np.empty((3,3,3,3,4), dtype=object)
for e in product(range(3),repeat=4):
    grid[e] = gamma(tuple(i+4 for i in e))
g = tuple(grid[0,0,0,0])
print("at (4,4,4,4): gamma, H ascending, discriminant:", g, chow(g), disc(g))
print("grid discriminant range:", min(disc(grid[e]) for e in np.ndindex((3,)*4)),
      max(disc(grid[e]) for e in np.ndindex((3,)*4)))

# Each chain chooses at most two labels per block before it takes that
# whole block. Hence interpolation is exact in each shifted size n_i-4.
P = grid.copy()
for axis in range(4):
    v = np.moveaxis(P,axis,0)
    f0,f1,f2 = v.copy()
    v[0],v[1],v[2] = 2*f0, 4*f1-3*f0-f2, f2-2*f1+f0
# P represents 16*Gamma in the ordinary shifted monomial basis.
for n in [(7,8,11,17),(25,4,9,6)]:
    gv = tuple(sum(P[e+(j,)]*prod((k-4)**i for k,i in zip(n,e))
                   for e in np.ndindex((3,)*4)) for j in range(4))
    assert gv == tuple(16*x for x in gamma(n))

# Encode exponent vectors in base 9; no product below exceeds degree 8
# in any parameter, so integer addition of keys adds exponent vectors.
def enc(e):
    return sum(i*9**k for k,i in enumerate(e))
def mul(A,B):
    C = {}
    for i,x in A.items():
        for j,y in B.items():
            C[i+j] = C.get(i+j,0) + x*y
    return C

A,B,C,D = [{enc(e):int(P[e+(j,)]) for e in np.ndindex((3,)*4) if P[e+(j,)]}
           for j in range(4)]
bc,ad = mul(B,C),mul(A,D)
delta = {}
for k,T in [(1,mul(bc,bc)),(-4,mul(mul(A,C),mul(C,C))),
            (-4,mul(mul(B,D),mul(B,B))),(-27,mul(ad,ad)),(18,mul(ad,bc))]:
    for e,x in T.items():
        delta[e] = delta.get(e,0) + k*x
assert delta[0] == 16**4*disc(g)
vals = [delta.get(i,0) for i in range(9**4)]
print("16^4 * discriminant in shifted monomials: negative,zero,positive,min positive,constant:",
      sum(x<0 for x in vals),vals.count(0),sum(x>0 for x in vals),
      min(x for x in vals if x>0),delta[0])
print("discriminant at (4+u,4,4,4), coefficients ascending:",
      [str(Fraction(delta.get(i,0),16**4)) for i in range(9)])

# Look for a shorter family-wide certificate: rational separators where
# every shifted monomial coefficient has the required weak sign.
rows = [tuple(int(x) for x in P[e]) for e in np.ndindex((3,)*4)]
chosen = {}
for cost in range(2,151):
    for p in range(1,cost):
        q = cost-p
        if Fraction(p,q).denominator != q:
            continue
        ev = [a*q**3-b*p*q*q+c*p*p*q-d*p**3 for a,b,c,d in rows]
        for sign in (-1,1):
            if sign*ev[0]>0 and all(sign*x>=0 for x in ev):
                t = Fraction(-p,q)
                if (sign == -1 or (-1 in chosen and t < chosen[-1][0])):
                    chosen.setdefault(sign,(t,ev[0],sum(x!=0 for x in ev),
                                            min(abs(x) for x in ev if x)))
    if len(chosen)==2:
        break
print("uniform separators (sign: (t, scaled constant, nonzero count, min abs nonzero)):",
      chosen)
```
