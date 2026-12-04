```python
from itertools import product
from math import comb
import numpy as np

# Layer i places (x,y,z) on coordinates i,i+1,i+2 modulo r.
# Use all five-term multiplicity tables on each of two explicit alphabets.
alphabets = (
    ((1,0,0), (1,1,0), (1,0,1), (1,1,1)),
    ((1,0,0), (0,1,0), (0,0,1), (2,2,2)),
)
tables = []
for h, alphabet in enumerate(alphabets):
    for m in product(range(6), repeat=4):
        if sum(m) == 5:
            terms = tuple(g for g,n in zip(alphabet,m) for _ in range(n))
            tables.append((h,m,terms))

n = len(tables)
T = np.zeros((n,6,9,9), dtype=np.uint64)
for j,(_,_,terms) in enumerate(tables):
    for mask in range(32):
        x,y,z = (sum(g[c] for i,g in enumerate(terms) if mask >> i & 1) % 3
                 for c in range(3))
        for t in range(3):
            T[j,mask.bit_count(),3*((-x)%3)+t,3*((t+y)%3)+z] += np.uint64(1)

# Powers indexed by table, degree, starting state, ending state.
# Every entry in a run of length d is <= 2^(5d). The final trace counts
# each indexed subset once, so binom(5r,3r) bounds the entire dot product.
R = 13
assert 5*(R-1) < 64 and max(comb(5*r,3*r) for r in range(4,R+1)) < 2**64
P = {1:T}
for d in range(2,R):
    old = P[d-1]
    new = np.zeros((n,5*d+1,9,9),dtype=np.uint64)
    for ell in range(6):
        new[:,ell:ell+old.shape[1]] += old @ T[:,ell:ell+1]
    P[d] = new

def counts(a,b):
    k = 3*(a+b)
    lo,hi = max(0,k-5*b),min(k,5*a)
    left = np.ascontiguousarray(P[a][:,lo:hi+1]).reshape(n,-1)
    right = P[b][:,k-hi:k-lo+1][:,::-1].swapaxes(2,3)
    right = np.ascontiguousarray(right).reshape(n,-1)
    return left @ right.T

def independent_check(ids):
    r = len(ids)
    dp = np.zeros((3*r+1,)+(3,)*r,dtype=np.uint64)
    dp[(0,)*(r+1)] = 1
    for i,j in enumerate(ids):
        for g in tables[j][2]:
            shift = tuple(g[(c-i)%r] if (c-i)%r < 3 else 0 for c in range(r))
            dp[1:] += np.roll(dp[:-1],shift,axis=tuple(range(1,r+1)))
    return int(dp[(3*r,)+(0,)*r])

print("tables",n,"alphabet IDs and vectors",alphabets,flush=True)
for r in range(4,R+1):
    best = None
    tested = zeros = 0
    for a in range(1,r//2+1):
        b = r-a
        C = counts(a,b)
        if r == 4:
            for i,j in ((0,0),(15,84),(n-1,16)):
                assert int(C[i,j]) == independent_check([i]*a+[j]*b)
        zeros += int(np.count_nonzero(C == 0))
        tested += C.size
        i,j = np.unravel_index(C.argmin(),C.shape)
        item = (int(C[i,j]),a,tables[i][:2],b,tables[j][:2])
        if best is None or item < best:
            best = item
    print("r",r,"parameter tuples",tested,"zeros",zeros,
          "minimum, run A length/table, run B length/table",best,flush=True)
    if zeros:
        break
```
