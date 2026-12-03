```python
import numpy as np

# Independent audit: use the weight omega_6 + omega_7 and strong exchange.
C = 2*np.eye(8, dtype=np.int16)
for i,j in [(i,i+1) for i in range(6)] + [(2,7)]:
    C[i,j] = C[j,i] = -1
A = C.tolist()
lam = (0,0,0,0,0,1,1,0)  # Dynkin coordinates
weights, index = [lam], {lam:0}
parent, first, length, step = [-1], [-1], [0], []
for p,h in enumerate(weights):
    row = []
    for i in range(8):
        g = tuple(h[j]-h[i]*A[i][j] for j in range(8))
        if g not in index:
            index[g] = len(weights)
            weights.append(g)
            parent.append(p)
            first.append(i)
            length.append(length[p]+1)
        row.append(index[g])
    step.append(row)
N = len(weights)
assert N == 13440
L, step, parent, first = map(np.array, (length,step,parent,first))
depth = int(L.max())
powers = 1 << np.arange(8)
marks = (1<<5) | (1<<6)
Jmask = 255 ^ marks

# For minimal h of length <=8, h<=s*p iff min(h,s*h)<=p.
m = int((L<=8).sum())
strip = np.where(L[step[:m]] < L[:m,None], step[:m], np.arange(m)[:,None])
le = np.zeros((N,m), dtype=bool)
le[0,0] = True
M = np.empty((N,8,8), dtype=np.int16)  # columns are images of simple roots
M[0] = np.eye(8, dtype=np.int16)
D = np.full((N,depth), -1, dtype=np.int16)  # cosets of literal deletion products
for z in range(1,N):
    p,i,l = parent[z],first[z],L[z]
    le[z] = le[p,strip[:,i]]
    M[z] = M[p]
    M[z,i] -= C[i] @ M[p]
    D[z,0] = p
    D[z,1:l] = step[D[p,:l-1],i]
dr = (M.sum(axis=1)<0) @ powers
tops = np.flatnonzero((3<=L) & (L<=8) & (dr==marks))
K = L[tops]
inside = le[:,tops]

# For z=P*s_i*p, a deletion gives P*p. Compute its actual right descents
# from the heights of P*p(alpha_j), independently of its projected coset.
dm = np.zeros_like(D, dtype=np.uint8)
prefix_heights = np.ones((N,8), dtype=np.int16)
cur = np.arange(N)
for j in range(depth):
    ix = np.flatnonzero(L>j)
    c = cur[ix]
    i,p = first[c],parent[c]
    heights = (prefix_heights[ix,None,:] @ M[p])[:,0,:]
    dm[ix,j] = (heights<0) @ powers
    prefix_heights[ix] -= prefix_heights[ix,i][:,None]*C[i]
    cur[ix] = p
    assert np.all((0 <= D[ix,j]) & (L[D[ix,j]] < L[ix]))

# Every excluded reflection at an in-interval point occurs once among
# its deletions; the deleted word is not presumed reduced.
blocked = np.zeros_like(inside, dtype=np.int16)
for z,l in enumerate(L):
    blocked[z] = (~inside[D[z,:l]]).sum(axis=0)
assert np.all((blocked <= K) | ~inside)
pos = inside & (blocked < K)
zero = inside & (blocked == K)
anywhere = pos.copy()
counts = np.zeros((len(tops),4), dtype=np.int64)
sample = None
for z,l in enumerate(L):
    d = D[z,:l]
    # Each strict lower element is below an ambient coatom. Projection
    # preserves order, so its minimal representative is below a projected deletion.
    anywhere[z] |= anywhere[d].any(axis=0)
    if not zero[z].any():
        continue
    literal = (dm[z,:l] & Jmask)==0
    allowed = inside[d] & zero[z]
    hits = pos[d] & zero[z]
    counts += np.stack((allowed.sum(axis=0), allowed[literal].sum(axis=0),
                        hits.sum(axis=0), hits[literal].sum(axis=0)),axis=1)
    both = allowed[literal].any(axis=0) & allowed[~literal].any(axis=0)
    for a in np.flatnonzero(both):
        score = (int(l-K[a]),int(K[a]),z,int(a))
        if sample is None or score < sample:
            sample = score

print("k : tops, intervals, zero bottoms, zero+positive anywhere, "
      "all upward images at zero, literal maximal upward images at zero, "
      "positive images before/after maximality, largest zero-bottom corank")
for k in range(3,9):
    mask = K==k
    print(k, int(mask.sum()), int(inside[:,mask].sum()), int(zero[:,mask].sum()),
          int((zero[:,mask] & anywhere[:,mask]).sum()), *counts[mask].sum(axis=0).tolist(),
          int(L[zero[:,mask].any(axis=1)].max()-k))
print("total upward images, literal, positive raw, positive literal:", counts.sum(axis=0).tolist())

def word(z):
    out = []
    while z:
        out.append(int(first[z])+1)
        z = parent[z]
    return tuple(out)

if sample is not None:
    gap,k,z,a = sample
    print("sample w=w0*v, x=w0*z: v,z words",word(tops[a]),word(z),
          "lengths w,x",120-k,120-int(L[z]),"degree x",120-int(blocked[z,a]))
    P = np.eye(8,dtype=np.int16)
    excluded = []
    for j,s in enumerate(word(z)):
        i = s-1
        root = tuple(map(int,P[:,i]))
        c = D[z,j]
        if inside[c,a]:
            desc = tuple(i+1 for i in range(8) if not (int(dm[z,j]) & (1<<i)))
            print("upward image: left root, actual D_R, degree, maximal:",
                  root,desc,120-int(blocked[c,a]),not bool(dm[z,j] & Jmask))
        else:
            excluded.append(root)
        P -= P[:,i,None]*C[i,None,:]
    assert np.array_equal(P,M[z]) and len(excluded)==k
    print("excluded left roots at x:",excluded)
```
