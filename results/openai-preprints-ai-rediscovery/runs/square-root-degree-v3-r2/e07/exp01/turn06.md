```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Project the parity extension onto all layers with TWO marked coordinates,
# without imposing a permutation symmetry. Work on the specified target.
D = (1,3,5,7)
N = np.array([0,14,105,463,1639,4353,7853,9136,6435], dtype=np.int64)
A64 = np.array([170,-398,510,-346], dtype=np.int64)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,h,d):
    return sum((-1)**i*C(d,i)*C(n-d,h-i) for i in range(h+1))
def scaled(M):
    q = int(sp.ilcm(*(sp.denom(x) for x in M)))
    return np.array(q*M,dtype=np.int64),q

# B_i(h) counts positive h-sets containing i. W_i(d) is 64 times the
# sum of the level-d coefficients containing i. Reconstruct the one-mark
# types first; the four displayed counts determine a type injectively.
H = np.arange(1,9,dtype=np.int64)
H1 = np.array([1,2,3,5])
J = H1-1
M = sp.Matrix([[K(14,h-1,d-1) for d in D] for h in range(1,9)])
R,q = scaled(M[J.tolist(),:].inv())
F,fd = scaled(M*M[J.tolist(),:].inv())
lo = np.array([max(0,N[h]-C(15,h)) for h in H])
hi = np.array([min(N[h],C(15,h-1)) for h in H])
B0 = np.array(list(product(*(range(lo[j],hi[j]+1) for j in J))),dtype=np.int64)
z = 16*B0-H1*N[H1]
num = z@F.T+fd*H*N[H]
wn = q*np.array(D)*A64-64*(z@R.T)
ok = (np.all(num%(16*fd)==0,axis=1) & np.all(num>=16*fd*lo,axis=1) &
      np.all(num<=16*fd*hi,axis=1) & np.all(wn%(16*q)==0,axis=1))
B = num[ok]//(16*fd)
W = wn[ok]//(16*q)
assert len(B)==257 and np.array_equal(B[:,J],B0[ok])

# B_ij(h) counts positive h-sets containing both marks.
# Writing U_d=64*sum_{S contains i,j, |S|=d} fhat(S), we have exactly
# 128*B_ij(h) = base_ij(h) + 4*sum_d K(12,h-2,d-2)*U_d, d=3,5,7.
# To derive it, group characters according to whether 0,1,2 of the marks
# belong to S: their sums on this cell are K0, -K1, K2, respectively.
# Here Kr=K(14,h-2,d-r), and K0+2*K1+K2=4*K(12,h-2,d-2).
hs = np.arange(2,9,dtype=np.int64)
H2 = np.array([2,3,5])
P = H2-2
K0 = np.array([[K(14,h-2,d) for d in D] for h in hs])
K1 = np.array([[K(14,h-2,d-1) for d in D] for h in hs])
T = 4*sp.Matrix([[K(12,h-2,d-2) for d in D[1:]] for h in hs])
TR,tq = scaled(T[P.tolist(),:].inv())
T = np.array(T,dtype=np.int64)
c11 = np.array([C(14,h-2) for h in hs])
c10 = np.array([C(14,h-1) for h in hs])
c00 = np.array([C(14,h) for h in hs])
base0 = 64*c11+K0@A64
# Enumerate the three pair counts as offsets below their attainable maxima.
# There are only 15 negative weight-five sets, hence at most 16 offsets there.
dr = np.array(list(product(range(2),range(15),range(16))),dtype=np.int64)
edges = []
for i in range(len(B)):
    a = B[i,1:]
    b = B[:,1:]
    lower = np.maximum(0,np.maximum(a+b-N[hs],np.maximum(a,b)-c10))
    upper = np.minimum(c11,np.minimum(c00+a+b-N[hs],np.minimum(a,b)))
    assert np.all(upper[:,P]-lower[:,P] <= np.array([1,14,15]))
    base = base0-(W[i]+W)@(K0+K1).T
    v = upper[:,None,P]-dr[None,:,:]
    jj,ii = np.nonzero(np.all(v>=lower[:,None,P],axis=2))
    v = v[jj,ii]
    u = (128*v-base[jj][:,P])@TR.T
    valid = np.all(u%tq==0,axis=1)
    jj,v,u = jj[valid],v[valid],u[valid]//tq
    bv = base[jj]+u@T.T
    valid = (np.all(bv%128==0,axis=1) & np.all(bv>=128*lower[jj],axis=1) &
             np.all(bv<=128*upper[jj],axis=1))
    edges.append(np.column_stack((jj[valid],v[valid])).astype(np.int16))
adj = np.array([np.bincount(e[:,0],minlength=len(B)) for e in edges])
assert np.array_equal(adj,adj.T)
print("one-mark types",len(B),"ordered compatible type pairs",np.count_nonzero(adj),
      "ordered pair records",int(adj.sum()),flush=True)

# For fixed root i, its fifteen neighbors must sum to the known counts in
# all seven basis columns. Exclude a root only by an exact integer
# separating functional (or no available records). Iterate to stability.
def exclude(X):
    if not len(X): return ()
    if np.any(np.all(X==0,axis=1)): return None
    scale = np.maximum(1,np.max(abs(X),axis=0))
    Y = X/scale
    active = [0]
    for _ in range(120):
        r = linprog(np.zeros(X.shape[1]),A_ub=-Y[active],b_ub=-np.ones(len(active)),
                    bounds=[(None,None)]*X.shape[1],method="highs")
        if not r.success: return None
        values = np.einsum("ij,j->i",Y,r.x)
        j = int(np.argmin(values))
        if values[j]>0.01:
            c = r.x/scale
            for mag in (10**4,10**6,10**8,10**10):
                w = np.rint(c/max(abs(c))*mag).astype(np.int64)
                if int(np.max(abs(X)))*int(np.sum(abs(w)))<2**62 and np.min(X@w)>0:
                    return tuple(map(int,w))
            return None
        if j in active: return None
        active.append(j)
    return None

alive = np.ones(len(B),dtype=bool)
for step in range(len(B)+1):
    gone = []
    for i in np.flatnonzero(alive):
        e = edges[i]
        e = e[alive[e[:,0]]]
        obs = np.column_stack((B[e[:,0]][:,J],e[:,1:])).astype(np.int64)
        total = np.r_[H1*N[H1]-B[i,J], (H2-1)*B[i,H2-1]]
        cert = exclude(15*obs-total)
        if cert is not None: gone.append((i,cert))
    print("neighbor consistency round",step,"starting",int(alive.sum()),
          "excluded",len(gone),"sample certificate",gone[:1],flush=True)
    if not gone: break
    alive[[i for i,c in gone]]=False
    if not alive.any(): break
globalCert = exclude(16*B[alive][:,J]-H1*N[H1])
print("surviving types",int(alive.sum()),"global separator",globalCert,
      "singleton numerator distribution",sorted(Counter(map(int,W[alive,0])).items()))
```
