```python
from itertools import product, combinations
from functools import reduce
from math import gcd
import numpy as np

# Enlarge the selected template to a box: both incomplete pairs may now be
# ANY ternary mask, independently. Retain all other arcs, including loops
# between distinct offsets in the same layer.
n = 729
neg = np.array([sum(1 << ((-i)%6) for i in range(6) if a>>i&1)
                for a in range(64)], dtype=np.uint8)
add = np.array([[reduce(int.__or__, (1<<((i+j)%6) for i in range(6)
                 for j in range(6) if a>>i&1 and b>>j&1), 0)
                 for b in range(64)] for a in range(64)], dtype=np.uint8)
pop = np.array([a.bit_count() for a in range(64)], dtype=np.int16)
states = [(a,b) for a,b in product(range(64),repeat=2) if a&b == 0]
# b is in forward coordinates: the actual reverse mask is neg[b].
a,b = np.array(states,dtype=np.uint8).T
full = np.flatnonzero((a|b)==63)
partial = np.flatnonzero((a|b)!=63)
base = [[36,0,57,2],[63,4,0,0],[48,0,36,63],[31,0,0,32]]
A = [[np.uint8(x) for x in row] for row in base]
A[1][2], A[2][1] = a[:,None], neg[b[:,None]]
A[1][3], A[3][1] = a[None,:], neg[b[None,:]]
Q = np.empty((n,n,4,4),dtype=np.int16)
for i,j in product(range(4),repeat=2):
    t = A[i][j]
    for k in range(4):
        t = t | add[A[i][k], A[k][j]]
    Q[:,:,i,j] = 2*pop[A[i][j]] - pop[t]
original = (states.index((0,int(neg[16]))), states.index((0,int(neg[3]))))
assert Q[original].tolist() == [[-1,-4,2,-4],[6,0,-6,-6],[-2,-4,-1,6],[4,-1,-6,-3]]

# For each completed matrix independently construct a nonnegative integral
# dual, not assuming any earlier census. Cache by the exact recomputed Q.
corners = np.concatenate((Q[full].reshape(-1,16),Q[:,full].reshape(-1,16)))
unique, inv = np.unique(corners,axis=0,return_inverse=True)
U = unique.reshape(-1,4,4)
D = np.zeros((len(U),4),dtype=np.int32)
remaining = np.arange(len(U))
small = sorted((y for y in product(range(9),repeat=4)
                if 0 < sum(y) <= 8 and reduce(gcd,y)==1),
               key=lambda y:(sum(x!=0 for x in y),sum(y),y))
for y in small:
    good = (np.array(y,dtype=np.int32) @ U[remaining] <= 0).all(axis=1)
    D[remaining[good]] = y
    remaining = remaining[~good]
    if not len(remaining): break

def det(r,s,t):
    return r[0]*(s[1]*t[2]-s[2]*t[1])-r[1]*(s[0]*t[2]-s[2]*t[0])+r[2]*(s[0]*t[1]-s[1]*t[0])

def extreme(T):
    rows = np.vstack((np.eye(4,dtype=int),T.T)).tolist()
    for tri in combinations(rows,3):
        v = tuple((-1)**k*det(*(r[:k]+r[k+1:] for r in tri)) for k in range(4))
        if max(v)<=0: v = tuple(-x for x in v)
        if min(v)>=0 and max(v)>0 and (v @ T <= 0).all():
            return np.array(v)//reduce(gcd,v)
    raise ArithmeticError(("no completed dual",T.tolist()))
for k in remaining:
    D[k] = extreme(U[k])
assert (D>=0).all() and (D.max(1)>0).all() and ((D[:,None,:]@U)<=0).all()
cut = len(full)*n
Dx = D[inv[:cut]].reshape(64,n,4)
Dy = D[inv[cut:]].reshape(n,64,4)
print("completed matrices, unique, needing extreme search, distinct chosen duals:",
      len(corners),len(U),len(remaining),len(np.unique(D,axis=0)))

# Examine EVERY completion of EITHER incomplete pair. First test I,I;
# then solve T diag(p)>=M, Z=I exactly by column lower bounds. 60 is a
# common multiple of every possible positive matrix entry.
seen = np.zeros((n,n),dtype=np.uint16)
direct = np.zeros_like(seen)
scaled = np.zeros_like(seen)
for axis in range(2):
    q = Q if axis==0 else Q.swapaxes(0,1)
    cnt, ce, cs = (v if axis==0 else v.T for v in (seen,direct,scaled))
    for k,f in enumerate(full):
        ix = np.flatnonzero(((a & b[f])==0) & ((b & a[f])==0) & ((a|b)!=63))
        M = q[ix]
        T = q[f]
        d = Dx[k] if axis==0 else Dy[:,k]
        ent = (T>=M).all(axis=(-1,-2))
        invpos = np.where(T>0,60//np.maximum(T,1),0)
        lo = np.maximum(0,(M*invpos).max(axis=-2))
        ok = (T[None,:,:,:]*lo[:,:,None,:] >= 60*M).all(axis=(-1,-2))
        assert np.all(~ent|ok)
        # Exact transported dual is the already computed integer d since Z=I.
        residual = (d[None,:,None,:] @ M).squeeze(-2)
        assert not ((residual.max(axis=-1)>0) & ok).any()
        cnt[ix] += 1
        ce[ix] += ent
        cs[ix] += ok

ix = np.ix_(partial,partial)
s,e,h = (v[ix] for v in (seen,direct,scaled))
print("both incomplete: templates, completions, entrywise transfers, diagonal-P transfers including entrywise:",
      s.size,int(s.sum()),int(e.sum()),int(h.sum()))
print("templates covered entrywise, only diagonal-P, neither:",
      int((e>0).sum()),int(((e==0)&(h>0)).sum()),int((h==0).sum()))
hard = np.argwhere(h==0)
if len(hard):
    print("first remaining (forward, reflected reverse) mask pairs and Q:")
    for i,j in hard[:4]:
        x,z = partial[i],partial[j]
        print(states[x],states[z],Q[x,z].tolist())
print("complete test-case box obtained by adding any subset of the originally free arcs:")
def extends(k):
    return np.flatnonzero(((a&a[k])==a[k]) & ((b&b[k])==b[k]) & ((a|b)!=63))
sub = np.ix_(extends(original[0]),extends(original[1]))
print("both still incomplete; templates, entrywise-covered, diagonal-P-covered:",
      seen[sub].size,int((direct[sub]>0).sum()),int((scaled[sub]>0).sum()))
```
