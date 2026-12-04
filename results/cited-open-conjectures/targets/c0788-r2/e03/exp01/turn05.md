```python
import itertools as it
import math
from collections import Counter
import numpy as np

heights = (0, 1, 2, 8, 3, 7)
sizes = (4, 3, 3, 3, 2, 2)
def signature(row):
    out = []
    for k in range(len(row)+1):
        z = {sum(p)%9 for p in it.combinations(row,k)}
        out.append((len(z)-1,len({x%3 for x in z})-1))
    return tuple(out)

wanted = {2: ((0,0),(1,0),(0,0)),
          3: ((0,0),(2,0),(2,0),(0,0)),
          4: ((0,0),(3,1),(5,1),(3,1),(0,0))}
rows = {c:[r for r in it.combinations(range(9),c) if signature(r)==sig]
        for c,sig in wanted.items()}
assert [len(rows[c]) for c in (4,3,2)] == [18,3,9]

# Split by height. Entry [k,x,y] is the exact coefficient for one half-set.
def half(J):
    configs = [tuple((x,heights[j]) for j,r in zip(J,rs) for x in r)
               for rs in it.product(*(rows[sizes[j]] for j in J))]
    A = np.zeros((len(configs),10,9,9),dtype=np.int32)
    for i,points in enumerate(configs):
        v = A[i]
        v[0,0,0] = 1
        for x,y in points:
            v[1:] += np.roll(v[:-1],(x,y),axis=(1,2))
    n = len(configs[0])
    assert np.all(A.sum(axis=(2,3)) == [math.comb(n,k) for k in range(10)])
    return configs,A

left,A = half((0,1,2))
right,B = half((3,4,5))
def pair(A,B):
    # Match k with 9-k and each residue with its additive inverse.
    C = B[:,::-1]
    for axis in range(2,B.ndim):
        C = np.take(C, (-np.arange(B.shape[axis]))%B.shape[axis], axis=axis)
    return A.reshape(len(A),-1) @ C.reshape(len(B),-1).T

N = pair(A,B)
assert N.size == 39366
T = math.comb(17,9)
U = [(1,s) for s in range(9)] + [(s,1) for s in (0,3,6)]
x,y = np.indices((9,9))
def project(A,labels):
    return np.stack([A[:,:,labels==j].sum(axis=2,dtype=np.int32) for j in range(9)],axis=2)
def mod3(A):
    return A.reshape(len(A),10,3,3).sum(axis=2,dtype=np.int32)

scores = []
for a,b in U:
    labels = (a*x+b*y)%9
    L,R = project(A,labels),project(B,labels)
    P,Q = pair(L,R),pair(mod3(L),mod3(R))
    scores.append(9*P-2*Q)
    if (a,b)==(0,1):
        assert np.all(P==2425) and np.all(Q==8110)
total = np.sum(scores,axis=0)
assert np.array_equal(total-3*T,81*N)
hist = sorted(Counter(map(int,N.ravel())).items())
print("N histogram (coefficient, number of sets):",hist)
print("zero survivors:",int(np.count_nonzero(N==0)))
print("eleven nonhorizontal scores: required sum",3*T-5605,
      "attainable min/max",int(total.min()-5605),int(total.max()-5605))
i,j = np.unravel_index(N.argmin(),N.shape)
example = left[i]+right[j]
assert len(set(example))==17
brute = sum(sum(x for x,y in p)%9==0 and sum(y for x,y in p)%9==0
            for p in it.combinations(example,9))
assert brute==N[i,j]
print("minimum example:",example)
print("its direct nine-subset count:",brute,"scores in order",U,":",
      [int(s[i,j]) for s in scores])
if hist[0][0]==0:
    i,j = np.argwhere(N==0)[0]
    print("COUNTEREXAMPLE:",left[i]+right[j])
```
