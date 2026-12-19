```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import combinations, product
from random import Random
from math import comb
import numpy as np

# At site i, put three copies of a five-term atom on i,...,i+3 cyclically.
# Its first four terms are a Z/8 basis; the fifth is minus their sum.
# Thus in one layer zero sum requires all five selected multiplicities
# equal (they range from 0 to 3). Local zero sums alone cannot give 8r
# for r=4 or 6. Rows below are the four basis vectors, not their columns.
rng = Random(8051204)
atoms, seen = [], set()
while len(atoms) < 48:
    U = np.eye(4, dtype=int)
    for _ in range(rng.randrange(16)):
        a,b = rng.sample(range(4),2)
        U[a] = (U[a] + rng.choice((1,2,3,4,5,6,7))*U[b]) % 8
    for a in range(4):
        U[a] = rng.choice((1,3,5,7))*U[a] % 8
    atom = tuple(sorted(tuple(map(int,row)) for row in
                        np.vstack((U,(-U.sum(axis=0))%8))))
    if atom not in seen:
        seen.add(atom)
        atoms.append(atom)

# Half-arc form of the same transfer trace: store the local polynomial
# by its net boundary residues. For arcs of <=3 layers there is no
# internal coordinate to eliminate. Identify cyclically coincident
# boundary coordinates, then glue two arcs at opposite residues.
def arc(word,r,cap=None):
    n = 15*len(word)
    cap = n if cap is None else min(n,cap)
    D = np.zeros((cap+1,)+(8,)*r, dtype=np.uint64)
    D[(0,)*(r+1)] = 1
    used = 0
    for i,c in enumerate(word):
        axes = tuple(1+(i+j)%r for j in range(4))
        for g in atoms[c]:
            for _ in range(3):
                h = min(cap,used+1)
                D[1:h+1] += np.roll(D[:h],g,axis=axes)
                used += 1
    return D.reshape(cap+1,-1)

def opposite(r,offset):
    n = np.arange(8**r,dtype=np.intp)
    p = np.zeros_like(n)
    for j in range(r):
        p = 8*p + ((-(n >> (3*(r-1-(j+offset)%r)))) & 7)
    return p

def small_gram(left,right,r,a):
    k = 8*r
    lo,hi = max(0,k-15*(r-a)),min(k,15*a)
    p = opposite(r,a)
    X = np.ascontiguousarray(left[:,lo:hi+1],dtype=np.float64).reshape(len(left),-1)
    Y = np.ascontiguousarray(np.take(right[:,k-hi:k-lo+1][:,::-1],p,axis=2),
                             dtype=np.float64).reshape(len(right),-1)
    F = X @ Y.T
    assert F.max() < 2**53  # nonnegative integer products and partial sums
    return F.astype(np.int64)

arcs = np.array([arc((i,i),4) for i in range(len(atoms))])
F = small_gram(arcs,arcs,4,2)
assert (F==F.T).all()
i,j = min(combinations(range(48),2),key=lambda p:F[p])
h = min((v for v in range(48) if v not in (i,j)),key=lambda v:(F[i,v]+F[j,v],v))
ids = (i,j,h)
u,v = map(int,np.unravel_index(F.argmin(),F.shape))
assert int(arc((u,u,v,v),4,32)[32,0]) == int(F[u,v])
print("C8 r4 AABB",F.size,"zeros",int((F==0).sum()),"min",int(F.min()),
      "minimizer atom IDs",u,v,"chosen",ids,flush=True)
for t,c in enumerate(ids):
    print("symbol",t,"atom",atoms[c],flush=True)
del arcs,F

words2 = list(product(range(3),repeat=2))
A = np.array([arc(tuple(ids[c] for c in w),4) for w in words2])
F = small_gram(A,A,4,2)
u,v = np.unravel_index(F.argmin(),F.shape)
print("C8 r4 arbitrary words",F.size,"zeros",int((F==0).sum()),
      "min",int(F.min()),"word",words2[u]+words2[v],flush=True)
del A,F

# r=6: split at three layers. A half has at most binom(45,22)
# indexed choices in any degree, so two base-2^22 limbs suffice.
# Each limb-dot has 8^6 terms and is strictly below 2^64.
p = opposite(6,3)
base = 2**22
assert comb(45,22)<base**2 and len(p)*(base-1)**2<2**64
def glue(A,B):
    total = 0
    for l in range(3,46):
        x,y = A[l], B[48-l,p]
        if len(p)*int(x.max())*int(y.max()) < 2**64:
            total += int(x @ y)
        else:
            x0,x1 = x & (base-1),x >> 22
            y0,y1 = y & (base-1),y >> 22
            total += (int(x0@y0) + base*(int(x0@y1)+int(x1@y0))
                      + base**2*int(x1@y1))
    return total

def least_rotation(w):
    return min(w[j:]+w[:j] for j in range(len(w)))

for d in (2,3):
    results = {}
    for period in product(range(3),repeat=d):
        key = least_rotation(period)
        if key not in results:
            w = tuple(ids[c] for c in key)*(6//d)
            A = arc(w[:3],6)
            B = A if w[:3]==w[3:] else arc(w[3:],6)
            results[key] = glue(A,B)
            del A,B
    vals = [results[least_rotation(w)] for w in product(range(3),repeat=d)]
    print("C8 r6 period dividing",d,"labelled periods",len(vals),
          "zeros",vals.count(0),"min",min(vals),"minimizing period",
          min(results,key=results.get),flush=True)
```
