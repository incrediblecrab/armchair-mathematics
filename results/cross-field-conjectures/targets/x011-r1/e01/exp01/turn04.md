```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, comb
import numpy as np

# Bound the t=1/2 pencil simultaneously over unrestricted n=4 preparations
# AND independent decoder axes. For unit w let T_i be its correlation maps
# and C=(T_1^T T_1+T_2^T T_2)/2. Anticommutation gives lambda1+lambda2<=1.
# h_j=(T_1^T o_1j+T_2^T o_2j)/2 satisfies |u.h_j|^2<=u^T C u,
# so all four h_j lie in ONE ellipsoid. Its squared semiaxes are dominated
# by (1-c,c,c), 0<=c<=1/2: take c=min(lambda2,1/2), in decreasing
# eigenvalue order. Maximizing over the preparations gives E_s |sum s_j h_j|.
# This time no preparation or decoder is snapped to a grid: the rational
# polytope below is an OUTER cover for the ellipsoid's underlying unit ball.

def tangent_vertices(normals):
    ans = []
    for (a,b,d),(e,f,g) in zip(normals,normals[1:]):
        assert a*a+b*b==d*d and e*e+f*f==g*g
        ans.append((F(d*f-b*g,a*f-b*e),F(a*g-d*e,a*f-b*e)))
    return ans

mer = tangent_vertices([(1,0,1),(24,7,25),(4,3,5),(3,4,5),(7,24,25),(0,1,1)])
lon = tangent_vertices([(1,0,1),(4,3,5),(3,4,5),(0,1,1)])
D = 512
vertices = []
for z,b in mer:
    for x,y in lon:
        for i,j in product((-1,1),repeat=2):
            vertices.append((ceil(D*z),i*ceil(D*b*x),j*ceil(D*b*y)))
# Convexity, independent coordinate sign flips, and upward rounding of
# positive components preserve containment. Global sign of each decoder
# can be dropped, so only z>=0 is stored.
V = np.array(sorted(set(vertices)),dtype=np.int64)
G = np.array([(1,)+s for s in product((-1,1),repeat=3)], dtype=np.int64)
den = 128
# Each [lo,hi]/128 is covered by the larger box ellipsoid with squared
# semiaxes ((128-lo)/128, hi/128, hi/128).
edges = [0,1,2,3,4,6,8,10,12,16,20,24,28,32,36,40,44,48,56,64]
slabs = list(zip(edges,edges[1:]))
best = np.zeros(len(slabs),dtype=np.int64)
scale = 64
# Work in units 1/(8*D*128*scale); each upper sum is eight integer
# square-root ceilings. Check the ceilings by integer inequalities.
def process(idx):
    U = G @ V[np.array(idx)]
    Z = U[:,:,0]**2
    P = U[:,:,1]**2 + U[:,:,2]**2
    for ix,(lo,hi) in enumerate(slabs):
        a = ((128-lo)*Z+hi*P)*(128*scale**2)
        q = np.sqrt(a).astype(np.int64)
        q += (q*q<a)
        assert np.all(q*q>=a) and np.all((q==0)|((q-1)**2<a))
        best[ix] = max(best[ix],int(q.sum(axis=1).max()))

buf = []
count = 0
for tup in combinations_with_replacement(range(len(V)),4):
    # Simultaneous transverse signed permutations map any first vector
    # to x>=y>=0; permutation symmetry also allows any member to be first.
    # Keep every multiset with at least one representative in that sector.
    if not any(V[i,1]>=V[i,2]>=0 for i in tup):
        continue
    buf.append(tup)
    count += 1
    if len(buf)==2048:
        process(buf)
        buf.clear()
if buf:
    process(buf)
print("outer vertices up to sign:",len(V),"tested multisets:",count)
for (lo,hi),b in zip(slabs,best):
    ub = F(int(b),8*D*128*scale)
    print((lo,hi),str(ub),"EXCLUDED" if ub<=F(3,2) else "not resolved")

# Exact reduction for EVERY odd m, stronger than fixing preparations in
# the tail. For |k|>=3, separate |k|h0+sum s_j h_j into (|k|-3)h0 and
# three h0+s_j h_j. The expected norm of each pair is <=1 by the two-
# setting bound (or by the ellipsoid's top-two squared semiaxis sum).
# For |k|=1 the optimized conditional bound is the n=4 support value.
# Hence a certified n=4 cap of 3/2 implies beta_n throughout that slab.
for m in range(1,202,2):
    mass1 = 2*comb(m,(m+1)//2)
    tail = sum(abs(2*j-m)*comb(m,j) for j in range(m+1) if abs(2*j-m)>=3)
    assert F(tail,2**m)+F(3*mass1,2**(m+1)) == F((m+3)*comb(m+2,(m+2)//2),2**(m+2))
print("block reduction binomial identity checked for odd m=1..201")
```
