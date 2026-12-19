```python
from itertools import product
from math import comb, prod
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

start = monotonic()
# Mark coordinates 14 and 30. Cell order:
# 5..13, 1..2, 3..4, 15, 16, 17, 18..29, 14, 30.
d = np.array([9, 2, 2, 1, 1, 1, 12, 1, 1], dtype=np.int16)
H = lambda a: sum(comb(a,j) for j in range(a//2+1,a+1))
M = max(H(a)*H(b)*2**(30-a-b)
        for a in range(2,29,2) for b in range(2,31-a,2))
assert M == 170532508

def swap(v):
    a,b,c,e,f,g,h,s,t = v
    return (a,c,b,e,g,f,h,s,t)

V, W, mask = [], [], []
common = 0
for v in product(*(range(int(z)+1) for z in d)):
    a,b,c,e,f,g,h,s,t = v
    k = sum(v)
    inside = (a+s+b+c, a+s+c+e+f, a+s+b+e+g)
    m = sum(1<<j for j,z in enumerate(inside) if z >= 8 and k-z <= 7)
    if not m:
        continue
    w = prod(comb(int(z),i) for z,i in zip(d,v))
    if m == 7:
        common += w
    else:
        V.append(v); W.append(w); mask.append(m)
idx = {v:i for i,v in enumerate(V)}
swap_id = np.array([idx[swap(v)] for v in V])
V = np.array(V, dtype=np.int16)
W = np.array(W, dtype=np.int64)
mask = np.array(mask)
assert all(common + W[(mask & m)!=0].sum() == M for m in (1,2,4))
K = V.sum(axis=1)
N = len(V)
adj = np.zeros((N,N), dtype=bool)
for i in range(N):
    j = np.flatnonzero((mask[i+1:] & mask[i]) == 0) + i+1
    ov = np.maximum(0,V[j]+V[i]-d).sum(axis=1)
    j = j[ov <= np.maximum(1,K[j]+K[i]-29)]
    adj[i,j] = adj[j,i] = True
print("marked profiles, common weight, conflict edges:",
      N, common, int(adj.sum()//2), flush=True)

# Equal-neighborhood profiles of equal mask are nonadjacent twins.
# Their weighted mean satisfies every clique inequality on the quotient.
packed = np.packbits(adj,axis=1)
keys, reps, grp = {}, [], []
for i in range(N):
    key = (int(mask[i]),packed[i].tobytes())
    if key not in keys:
        keys[key] = len(reps)
        reps.append(i)
    grp.append(keys[key])
grp = np.array(grp)
reps = np.array(reps)
G = len(reps)
A = adj[np.ix_(reps,reps)]
del adj, packed, keys
m = mask[reps]
sg = grp[swap_id[reps]]
assert np.array_equal(sg[grp],grp[swap_id]) and np.array_equal(sg[sg],np.arange(G))
# Averaging over exchange of Q and R preserves the fractional upper bound.
_, orb = np.unique(np.minimum(np.arange(G),sg),return_inverse=True)
orb = orb.ravel()
D = int(orb.max())+1
w = np.zeros(D,dtype=np.int64)
np.add.at(w,orb[grp],W)

# A certificate tight on all three products can use complementary-mask
# edges and triangles with masks 1,2,4. These triangles are valid for
# WHOLE marked profiles, not for arbitrary partial-profile densities.
i,j = np.nonzero(np.triu(A,1))
sel = (m[i] | m[j]) == 7
u,v = orb[i[sel]],orb[j[sel]]
key = np.unique(np.minimum(u,v)*D + np.maximum(u,v))
E = np.column_stack((key//D,key%D)).astype(np.int32)
T = []
for i in np.flatnonzero(m==1):
    if i > sg[i]:
        continue
    q = np.flatnonzero(A[i] & (m==2))
    r = np.flatnonzero(A[i] & (m==4))
    j,k = np.nonzero(A[np.ix_(q,r)])
    u,v = orb[q[j]],orb[r[k]]
    key = np.unique(np.minimum(u,v)*D + np.maximum(u,v))
    if len(key):
        T.append(np.column_stack((np.full(len(key),orb[i]),key//D,key%D)))
T = np.concatenate(T).astype(np.int32)
print("twin groups, symmetry variables, tight edge/triangle rows:",
      G,D,len(E),len(T),flush=True)

# Pack tight clique inequalities up to the profile weights. Any uncovered
# weight can always be paid for by x_i <= 1. The packing LP only proposes
# multipliers; the reported cardinality bound uses integer arithmetic.
rng = np.random.default_rng(20261203)
active = np.zeros(len(T),dtype=bool)
active[rng.choice(len(T),min(5000,len(T)),replace=False)] = True
best = Fraction(178810393)  # independently certified on unmarked partial profiles
for it in range(40):
    left = 280-(monotonic()-start)
    if left < 4:
        break
    C = T[active]
    ne,nt = len(E),len(C)
    rr = np.concatenate((E.T.ravel(),C.T.ravel()))
    cc = np.concatenate((np.tile(np.arange(ne),2),ne+np.tile(np.arange(nt),3)))
    B = coo_matrix((np.ones(len(rr)),(rr,cc)),shape=(D,ne+nt)).tocsc()
    obj = -np.repeat([2.,3.],[ne,nt])
    res = linprog(obj,A_ub=B,b_ub=w,bounds=(0,None),method="highs",
                  options={"time_limit":min(100.,left)})
    if not res.success:
        print("packing status:",res.message,flush=True)
        break
    den = 10**7
    y = np.maximum(0,np.rint(res.x*den)).astype(np.int64)
    cover = np.zeros(D,dtype=np.int64)
    for col in E.T:
        np.add.at(cover,col,y[:ne])
    for col in C.T:
        np.add.at(cover,col,y[ne:])
    residual = np.maximum(0,w*den-cover)
    ub = common + Fraction(int(y.sum())+int(residual.sum()),den)
    best = min(best,ub)
    print("round",it,"active triangles",nt,"nonzero edge/triangle multipliers",
          np.count_nonzero(y[:ne]),np.count_nonzero(y[ne:]),
          "exact marked upper bound",ub,flush=True)
    assert ub >= M
    if ub < M+1:
        print("CERTIFIED maximum over all unions of whole marked profiles:",M,
              "attained by P; threshold M+1 excluded.",flush=True)
        break
    price = -res.ineqlin.marginals
    gap = 3-price[T].sum(axis=1)
    cand = np.flatnonzero((gap>1e-7) & ~active)
    if not len(cand):
        print("tight-clique packing exhausted without an exclusion",flush=True)
        break
    # Add a most underpriced triangle incident with each affected vertex,
    # and a reproducible sample to diversify tied pricing solutions.
    peak = np.full(D,-np.inf)
    for col in T[cand].T:
        np.maximum.at(peak,col,gap[cand])
    pick = np.full(D,len(T),dtype=int)
    for col in T[cand].T:
        hit = gap[cand] >= peak[col]-1e-8
        np.minimum.at(pick,col[hit],cand[hit])
    active[pick[pick<len(T)]] = True
    active[rng.choice(cand,min(4500,len(cand)),replace=False)] = True
print("exact marked cardinality bracket:",M,best.numerator//best.denominator,
      "elapsed seconds",round(monotonic()-start,1),flush=True)
```
