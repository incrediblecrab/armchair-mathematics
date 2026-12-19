```python
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Orbit ID is the lexicographic index of (a,b9,b10,b11,b12,b13,c),
# where a and c count ones on [1,8] and [14,21].
d = np.array([8,1,1,1,1,1,8], dtype=np.int16)
x = np.array(list(product(*(range(int(k)+1) for k in d))), dtype=np.int16)
w = np.array([comb(8,int(row[0]))*comb(8,int(row[-1])) for row in x],
             dtype=np.int64)
A = (x[:,:3].sum(1)>=6) & (x[:,4:].sum(1)<=4)
B = (x[:,0]>=5) & (x[:,2:].sum(1)<=5)
C = (x[:,:5].sum(1)>=7) & (x[:,-1]<=3)
a = np.flatnonzero(A)
o = np.flatnonzero((B|C)&~A)
P = int(w[a].sum())
def K(m):
    r = m - m%2
    return (1<<(m-r))*sum(comb(r,j) for j in range(r//2+1,r+1))
assert P == max(K(m)*K(21-m) for m in range(2,20)) == 297992

def minima(ids, js):
    I = sum(np.maximum(0, x[ids,k,None]+x[js,k][None,:]-d[k])
            for k in range(len(d)))
    O = 21-x[ids].sum(1)[:,None]-x[js].sum(1)[None,:]+I
    return I,O
def conflict(ids,js):
    i,j = minima(ids,js)
    return (i<2)|(j<2)
E = conflict(o,a)
H = conflict(o,o)
assert not H.diagonal().any()
print("cardinalities A,B,C:", *(int(w[t].sum()) for t in (A,B,C)))
print("outsider orbit counts and weights B,C,both,union:",
      [(int(t.sum()),int(w[o[t]].sum())) for t in
       (B[o],C[o],B[o]&C[o],B[o]|C[o])])
nb,nc = E[B[o]].any(0), E[C[o]].any(0)
print("displaced weights B,C,intersection,union:",
      *(int(w[a[t]].sum()) for t in (nb,nc,nb&nc,nb|nc)))

# At the root this bipartite relaxation is exact even for partial orbits:
# each orbit-pair conflict graph is biregular, so an orbit-level flow
# lifts by spreading it uniformly over its actual conflict edges.
na,no = len(a),len(o)
src,sink = no+na,no+na+1
ei,ej = np.nonzero(E)
INF = int(w[o].sum())+1
def closure(allowed):
    idx = np.flatnonzero(allowed)
    keep = allowed[ei]
    r = np.r_[np.full(len(idx),src),ei[keep],no+np.arange(na)]
    c = np.r_[idx,no+ej[keep],np.full(na,sink)]
    cap = np.r_[w[o[idx]],np.full(int(keep.sum()),INF),w[a]]
    G = csr_matrix((cap,(r,c)),shape=(sink+1,sink+1))
    f = maximum_flow(G,src,sink)
    R = (G-f.flow).tocsr()
    R.eliminate_zeros()
    reach = breadth_first_order(R,src,return_predecessors=False)
    S = np.sort(reach[reach<no])
    N = E[S].any(0)
    gain = int(w[o[S]].sum()-w[a[N]].sum())
    assert gain == int(w[o[idx]].sum())-int(f.flow_value)
    return gain,S,N,int(f.flow_value)

full = np.ones(no,dtype=bool)
g,S,N,flow = closure(full)
print("root: flow, gain bound, selected/displaced weights, internal conflict pairs:",
      flow,g,int(w[o[S]].sum()),int(w[a[N]].sum()),
      int(H[np.ix_(S,S)].sum())//2,flush=True)

# Branch on exclusions for whole orbit profiles only. A negative result
# here does not transfer a priori to arbitrary partial-orbit choices.
stack = [full]
seen = set()
best = 0
nodes = 0
deadline = monotonic()+60
while stack and monotonic()<deadline and best==0:
    allowed = stack.pop()
    key = np.packbits(allowed).tobytes()
    if key in seen:
        continue
    seen.add(key)
    nodes += 1
    gain,S,N,_ = closure(allowed) if nodes!=1 else (g,S,N,flow)
    if gain<=0:
        continue
    ii,jj = np.nonzero(np.triu(H[np.ix_(S,S)],1))
    if not len(ii):
        ids = np.sort(np.r_[o[S],a[~N]])
        I,O = minima(ids,ids)
        assert int(I.min())>=2 and int(O.min())>=2
        best = gain
        print("CANDIDATE orbit IDs:",ids.tolist())
        print("expanded size, min intersection, min omissions:",
              int(w[ids].sum()),int(I.min()),int(O.min()))
        break
    u,v = S[ii],S[jj]
    k = np.lexsort((v,u,-(w[o[u]]+w[o[v]]),-np.minimum(w[o[u]],w[o[v]])))[0]
    for j in (v[k],u[k]):
        child = allowed.copy()
        child[j] = False
        stack.append(child)
print("whole-orbit branch: nodes, pending, positive gain:",nodes,len(stack),best)
```
