```python
import itertools as it
import numpy as np
from collections import Counter

# Seek an exact upper certificate for whole parameter cones, not just sampled t.
# For any PSD X, s+(A) <= ||A+X||_F^2. Lift a 7x7 Gram matrix K to X
# by assigning every tagged vertex in cell i the same Gram vector.
H = np.array([[int((i-j) % 7 in (2,3,4,5)) for j in range(7)] for i in range(7)], dtype=np.int64)
orders = np.array([(0,)+p for p in it.permutations(range(1,7)) if p[0] <= 3])
# Descending size order, modulo rotations and reflection.
assert len(orders) == 360
tri = np.triu_indices(7)
D = 48
B = 3*np.eye(3, dtype=np.int64)-np.ones((3,3), dtype=np.int64)
assert np.all(B@B == 3*B)  # B is PSD
remaining = np.arange(len(orders))
winners = {}
best = {}
radii = (4, 3, 2, 1, 0)
core_list = [c for c in it.combinations(range(7),3) if H[np.ix_(c,c)].sum()==6]

# K=N/D, N=W B W^t. Core vectors form an exact regular simplex.
# For fringe cells start with the least-squares fit to the core and
# independently shrink each vector; include every matching core.
for rad in sorted(it.product(radii,repeat=4),
                  key=lambda r:(len(set(r)),sum(abs(v-3) for v in r),r)):
    if not len(remaining):
        break
    for core in core_list:
        other = [i for i in range(7) if i not in core]
        W = np.zeros((7,3),dtype=np.int64)
        W[list(core)] = 4*np.eye(3,dtype=np.int64)
        for i,r in zip(other,rad):
            h = H[i,list(core)]
            assert h.sum() in (1,2)
            col = int(np.argmin(h) if h.sum()==2 else np.argmax(h))
            W[i,col] = r if h.sum()==2 else -r
        N = W@B@W.T
        # F controls quadratic terms, L the amount subtracted per equal tag.
        F = (D*H+N)**2 - (2*D//3)**2
        L = D*H*(D+2*N)
        p = orders[remaining]
        pref = F[p[:,:,None],p[:,None,:]].cumsum(axis=1).cumsum(axis=2)
        tag = L[p[:,:,None],p[:,None,:]].cumsum(axis=1).cumsum(axis=2)
        # t=sum_a delta_a 1_{prefix_a}. The exact lifted excess multiplied
        # by D² is delta^t pref delta - sum_a delta_a tag[a,a].
        err = np.maximum(pref[:,tri[0],tri[1]].max(axis=1),
                         -tag.diagonal(axis1=1,axis2=2).min(axis=1))
        ok = err<=0
        for idx,e in zip(remaining,err):
            if idx not in best or e < best[idx][0]:
                best[idx]=(int(e),core,rad)
        for idx in remaining[ok]:
            winners[int(idx)] = (core,rad)
        remaining = remaining[~ok]
        if not len(remaining):
            break

print("Cones certified for ALL sizes:",len(winners),"/",len(orders))
print("Witness examples (descending order; core, radii):",
      [(tuple(map(int,orders[i])),winners[i]) for i in sorted(winners)[:6]])
print("Uncovered counts by best excess coefficient:",Counter(best[i][0] for i in remaining))
print("First uncovered:",[(tuple(map(int,orders[i])),best[i]) for i in remaining[:15]])
print("Starting ray covered:",
      any(set(orders[i,:3])=={0,2,4} for i in winners))
```
