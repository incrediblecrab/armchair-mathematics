```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction

I = range(4)
f = [((0,3,5,7,7)[j.bit_count()] + (j == 12)) for j in range(16)]
assert all(f[i] <= f[i|j] and f[i]+f[j] >= f[i|j]+f[i&j]
           for i,j in product(range(16), repeat=2))

@cache
def rank(s):
    return min(f[j]+sum(s[k] for k in I if not (j >> k & 1)) for j in range(16))

# Since the marginal rank of a block is at most 3, 3 encodes a full block.
F = sorted((s for s in product(I, repeat=4)
            if all(rank(s[:k]+(s[k]+1,)+s[k+1:]) > rank(s)
                   for k in I if s[k]<3)), key=lambda s:(rank(s),s))
R = list(map(rank,F))
edges = [[(j,R[j]-R[i],[(k,a,b) for k,(a,b) in enumerate(zip(s,t)) if a<b<3])
          for j,t in enumerate(F) if i<j and all(a<=b for a,b in zip(s,t))]
         for i,s in enumerate(F)]
print("Flat types by rank:",[R.count(d) for d in range(8)],flush=True)

@cache
def gamma(n,m):
    N = (n,n,m,m)
    H = {}
    for i in reversed(range(len(F))):
        D = 7-R[i]
        h = [0]*D + [(-1)**D]
        for j,d,changes in edges[i]:
            w = -(-1)**d * prod(comb(N[k]-a,b-a) for k,a,b in changes)
            for k,c in enumerate(H[j]):
                for l in range(d+1):
                    h[k+l] += w*c
        H[i] = h
    h = H[0]
    g = []
    for k in I:
        g.append(h[k]-sum(c*comb(6-2*i,k-i) for i,c in enumerate(g)))
    assert h == [sum(c*comb(6-2*i,k-i) for i,c in enumerate(g) if k>=i)
                 for k in range(8)]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

for n,m in [(4,4),(4,16),(16,4),(16,16)]:
    g = gamma(n,m)
    print((n,m),"G ascending:",g,"discriminant:",disc(g),flush=True)

def differences(table):
    L = len(table)
    return {(i,j):sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*table[a][b]
                      for a in range(i+1) for b in range(j+1))
            for i,j in product(range(L),repeat=2)}

# In a chain, increments before a coordinate goes full telescope to <=2;
# going full has weight 1. Hence separate degrees <=4 for each gamma_k.
C = [differences([[gamma(4+i,4+j)[k] for j in range(5)] for i in range(5)])
     for k in I]
def interpolated(u,v):
    return tuple(sum(c*comb(u,i)*comb(v,j) for (i,j),c in T.items()) for T in C)
assert all(interpolated(n-4,m-4)==gamma(n,m) for n,m in [(9,11),(4,16),(16,4),(16,16)])
print("Gamma Newton coefficient ranges:",[(min(T.values()),max(T.values())) for T in C])

# Discriminant is quartic in the gamma coefficients, hence bidegree <=(16,16).
D = differences([[disc(interpolated(i,j)) for j in range(17)] for i in range(17)])
print("Discriminant Newton certificate: negative, zero, positive, least positive, constant:",
      sum(x<0 for x in D.values()),sum(x==0 for x in D.values()),
      sum(x>0 for x in D.values()),min(x for x in D.values() if x>0),D[0,0])

# Try to certify all three negative roots using two fixed rational test points.
active = [ij for ij in C[0] if any(T[ij] for T in C)]
ts = sorted({Fraction(-p,q) for p in range(1,33) for q in range(1,33)},
            key=lambda t:(abs(t.numerator)+t.denominator,t.denominator))
signs = {1:[], -1:[]}
for t in ts:
    p,q = t.numerator,t.denominator
    vals = {ij:sum(C[k][ij]*p**k*q**(3-k) for k in I) for ij in active}
    for s in (1,-1):
        vv = [s*v for v in vals.values()]
        if min(vv)>=0 and s*vals[0,0]>0:
            signs[s].append((t, min(vv), max(vv), vals[0,0]))
print("Separators (t, min/max signed active Newton coefficient, signed-polynomial value at base before sign adjustment):",
      next(((a,b) for a in signs[1] for b in signs[-1] if a[0]<b[0]),None))
```
