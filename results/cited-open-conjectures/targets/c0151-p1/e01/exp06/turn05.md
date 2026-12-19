```python
import itertools as it
import numpy as np

edges = [{i, (i+1) % 7} for i in range(7)]
H = np.array([[int(a.isdisjoint(b)) for b in edges] for a in edges], dtype=np.int64)
B = 3*np.eye(3, dtype=np.int64) - 1
orders = [(0,)+p for p in it.permutations(range(1,7)) if p[0] <= 3]
splits = {
    (0,2,3,5,1,4,6):(1,3), (0,2,4,5,3,6,1):(0,2),
    (0,2,4,6,1,5,3):(2,3), (0,2,5,3,1,4,6):(1,3),
    (0,3,2,5,4,1,6):(0,6), (0,3,5,1,6,2,4):(2,3),
    (0,3,5,2,4,1,6):(4,5)
}
regions = [(p,None) for p in orders]
children = {}
for p,(i,j) in splits.items():
    children[p] = [len(regions), len(regions)+1]
    regions.extend(((p,(i,j)), (p,(j,i))))

# Columns of U generate a size cone. On this cone every min(t_i,t_j)
# is linear, so its value on each generating column suffices.
U = np.zeros((len(regions),7,7), dtype=np.int64)
for b,(p,split) in enumerate(regions):
    U[b,list(p),:] = np.triu(np.ones((7,7), dtype=np.int64))
    if split is not None:
        i,j = split
        U[b,:,j] += U[b,:,i]
    assert np.all(np.diff(U[b,list(p),:], axis=0) <= 0)
mins = np.minimum(U[:,:,None,:], U[:,None,:,:]).reshape(-1,49,7)
smallest = U.min(axis=1)
sym = np.array([[(k+e*i)%7 for i in range(7)] for k in range(7) for e in (-1,1)])

def masks(r):
    # Rows are in cycle-edge order; columns correspond to core cells 0,2,4.
    a,b,c,d = r
    W = np.array([[4,0,0],[0,0,-a],[0,4,0],[-b,0,0],[0,0,4],
                  [0,0,c],[d,0,0]], dtype=np.int64)
    N = W@B@W.T
    N = N[sym[:,:,None],sym[:,None,:]]
    F = (48*H+N)**2 - 32**2
    L = 48*H*(48+2*N)
    M = U[:,None].swapaxes(-1,-2) @ F @ U[:,None]
    ell = (L.reshape(14,49) @ mins) - 48**2*smallest[:,None,:]
    # Sufficient exact test for u^T M u <= 0 on u >= 0.
    diag = M.diagonal(axis1=-2,axis2=-1)
    row = diag + np.maximum(M,0).sum(axis=-1) - np.maximum(diag,0)
    return ((row <= 0).all(axis=-1) & (ell >= 0).all(axis=-1)).any(axis=1)

rads = sorted((r for r in it.product(range(5), repeat=4)
               if r <= (r[1],r[0],r[3],r[2])),
              key=lambda r:(len(set(r)),sum(abs(v-3) for v in r),r))
table = np.array([masks(r) for r in rads])
whole = table.any(axis=0)
needed, missed = [], []
for k,p in enumerate(orders):
    if whole[k]:
        needed.append(k)
    elif p in children and all(whole[j] for j in children[p]):
        needed.extend(children[p])
    else:
        missed.append(p)
print("Strong bound s+ <= 4n²/9 - min(t_i):",
      "unsplit", int(whole[:360].sum()), "split", len(needed)-360+len(missed),
      "unresolved", missed, flush=True)
print("Required cuts:", [(p,splits[p]) for k,p in enumerate(orders)
                         if not whole[k] and p not in missed])
assert not missed
C = table[:,needed]
library = []
todo = np.ones(len(needed),dtype=bool)
while todo.any():
    j = int(C[:,todo].sum(axis=1).argmax())
    library.append(j)
    todo &= ~C[j]
for j in library[::-1]:
    rest = [k for k in library if k!=j]
    if rest and C[rest].any(axis=0).all():
        library.remove(j)
assert C[library].any(axis=0).all()
print("Reproducible radii library:", [rads[j] for j in library])
print("Cones certified by each template:", [int(C[j].sum()) for j in library],
      "union:",len(needed))
```
