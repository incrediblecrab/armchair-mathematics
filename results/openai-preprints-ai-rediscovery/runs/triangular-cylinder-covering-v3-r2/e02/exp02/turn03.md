```python
from itertools import product
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
import numpy as np

# Find a minimal repair to the diagonal/xor packing at the N=6 core.
# Coordinates p=i-(2*k-N), q=j are local to the layer.
N = 6
T = [(k,p,q) for k in range(1,N) for p,q in product(range(N-k),range(k))]
def standard(p,q):
    return p == q or p == (q ^ 1)
def keys(k,p,q):
    return (('p',k,p), ('q',k,q), ('xy',2*k-N+p,q))
R = {key for t in T for key in keys(*t)}
R = dict(zip(sorted(R), range(len(R))))
A = lil_matrix((len(R), len(T)))
lo, hi = np.zeros(len(R)), np.zeros(len(R))
for j,t in enumerate(T):
    for key in keys(*t):
        A[R[key], j] = 1
for (typ,k,_),r in R.items():
    hi[r] = 1 if typ == 'xy' else 2
    if (typ == 'p' and N-k <= k) or (typ == 'q' and k <= N-k):
        lo[r] = 2
res = milp([1-2*standard(p,q) for k,p,q in T],integrality=np.ones(len(T)),
           bounds=Bounds(0,1),constraints=LinearConstraint(A.tocsr(),lo,hi))
assert res.success
core = {t for t,val in zip(T,res.x) if val > .5}
std = {t for t in T if standard(*t[1:])}
print('drop',sorted(std-core),'add',sorted(core-std))

# Embed the six-layer parameter core at the far ends of the smaller sides.
# The shared coordinate q separates modified pixels from the standard block.
def packing(N):
    special = N%4 == 2
    m = (N-6)//2 if special else N
    assert m >= 0
    for k in range(1,N):
        w,h = N-k,k
        for q in range(min(m,h)):
            for p in (q,q^1):
                if p < min(m,w):
                    yield k,2*k-N+p,q
        if special and 0 < k-m < 6:
            for a,p,q in core:
                if a == k-m:
                    yield k,2*k-N+m+p,m+q
from collections import Counter
for N in range(3,81):
    S = list(packing(N))
    layers = Counter(k for k,i,j in S)
    assert all(layers[k]==2*min(k,N-k) for k in range(1,N))
    assert max(Counter((k,i) for k,i,j in S).values()) <= 2
    assert max(Counter((k,j) for k,i,j in S).values()) <= 2
    assert len({(i,j) for k,i,j in S}) == len(S)
print('exact integer capacity checks passed for all N=3..80')
for n in (6,10,16,24,64,100):
    a,b=(n-2)**2//4,(n+2)**2//4-1
    print('n',n,'optimal costs in pixel units:',a,b,'; target:',n*n/4)
```
