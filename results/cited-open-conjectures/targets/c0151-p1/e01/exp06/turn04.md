```python
import itertools as it
import numpy as np

# Compress the cone proof into a small reproducible witness library.
# Also test strictness: s+ <= 4*n^2/9 - min(t_i).
H = np.array([[int((i-j)%7 in (2,3,4,5)) for j in range(7)] for i in range(7)], dtype=np.int64)
B = 3*np.eye(3, dtype=np.int64) - 1
I = np.eye(7, dtype=np.int64)
D = 48
orders = [(0,)+p for p in it.permutations(range(1,7)) if p[0] <= 3]
old_splits = {(0,2,3,5,1,4,6):(1,3), (0,2,4,5,3,6,1):(0,2),
              (0,2,4,6,1,5,3):(2,3), (0,2,5,3,1,4,6):(1,3),
              (0,3,2,5,4,1,6):(0,6), (0,3,5,1,6,2,4):(2,3),
              (0,3,5,2,4,1,6):(4,5)}
core, fringe = [0,2,4], [1,3,5,6]
# Group templates up to the reflection i -> 4-i; allow all dihedral images.
rads = [r for r in it.product(range(5),repeat=4) if r <= (r[1],r[0],r[3],r[2])]
perms = np.array([[(k+e*i)%7 for i in range(7)] for k in range(7) for e in (-1,1)])
Fs, Ls = [], []
for r in rads:
    W = np.zeros((7,3), dtype=np.int64)
    W[core] = 4*np.eye(3, dtype=np.int64)
    for i,v in zip(fringe,r):
        h = H[i,core]
        W[i,h.argmin() if h.sum()==2 else h.argmax()] = v if h.sum()==2 else -v
    N0 = W@B@W.T
    N = N0[perms[:,:,None],perms[:,None,:]]
    Fs.append((D*H+N)**2 - 32**2)
    Ls.append(D*H*(D+2*N))
F,L = (np.array(a).reshape(-1,7,7) for a in (Fs,Ls))
ix = np.arange(7)
def cover(P,l):
    # For u>=0 drop negative off-diagonals and use 2*u_i*u_j<=u_i²+u_j².
    diag = P[:,ix,ix]
    ok = np.all(diag + np.maximum(P,0).sum(axis=2) - np.maximum(diag,0) <= 0, axis=1)
    return (ok & (l>=0).all(axis=1)).reshape(len(rads),14).any(axis=1)

labels, masks, unresolved, splits = [], [], [], {}
for p in orders:
    a = list(p)
    P = F[:,a,:][:,:,a].cumsum(axis=1).cumsum(axis=2)
    l = L[:,a,:][:,:,a].cumsum(axis=1).cumsum(axis=2)[:,ix,ix].T.copy()
    l[:,-1] -= D**2
    m = cover(P,l)
    if m.any():
        masks.append(m); labels.append((p,None))
        continue
    candidates = list(it.combinations(range(7),2))
    if p in old_splits:
        candidates.insert(0,old_splits[p])
    for i,j in candidates:
        R,S = I.copy(),I.copy()
        R[:,j] += I[:,i]
        S[:,i] += I[:,j]
        a1,a2 = cover(R.T@P@R,l@R),cover(S.T@P@S,l@S)
        if a1.any() and a2.any():
            masks.extend((a1,a2)); labels.extend(((p,(i,j)),(p,(j,i))))
            splits[p]=(i,j)
            break
    else:
        unresolved.append(p)
print("Strong strict certificate: unresolved",unresolved,"splits",splits,flush=True)
M = np.array(masks)
uncovered = np.ones(len(M),dtype=bool)
library = []
while uncovered.any():
    j = int(M[uncovered].sum(axis=0).argmax())
    library.append(j)
    uncovered &= ~M[:,j]
for j in library[::-1]:
    others = [k for k in library if k!=j]
    if others and M[:,others].any(axis=1).all():
        library.remove(j)
print("Leaves",len(M),"small library",[(rads[j],int(M[:,j].sum())) for j in library])
print("All leaves covered with this library:", M[:,library].any(axis=1).all())
```
