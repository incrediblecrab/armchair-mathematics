```python
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

folder = Path("ru4060-ew_9gg65")
data = np.load(folder/"suborbits.npz")
P, Q, B = data["P"], data["Q"], data["incidence"]
nx, ny = 1755, 2304
n = 1+nx+ny
Y = 1+nx
I = np.arange(n, dtype=np.int16)
S = np.concatenate((np.zeros((4,1), dtype=np.int16), P+1, Q+Y), axis=1)
rng = np.random.default_rng(4060)

def transversal(root):
    T = np.empty((n,n), dtype=np.int16)
    todo, seen = [root], {root}
    T[root] = I
    for v in todo:
        for p in S:
            w = int(p[v])
            if w not in seen:
                seen.add(w)
                todo.append(w)
                T[w] = p[T[v]]
    return T, todo

def stabilizer_orbits(root,T,todo):
    # All Schreier generators, compressed by discarding any generator
    # that does not merge current point orbits.
    labels = np.arange(n)
    for v in rng.permutation(todo):
        for p in S:
            w = p[v]
            s = np.argsort(T[w])[p[T[v]]]
            ls = labels[s]
            if not np.array_equal(ls,labels):
                m = int(labels.max())+1
                e = coo_matrix((np.ones(n,bool),(labels,ls)),shape=(m,m))
                _,parts = connected_components(e,directed=False)
                labels = parts[labels]
    return labels

T, todo = transversal(1)
lx = stabilizer_orbits(1,T,todo)[1:Y]
cx = np.bincount(lx)
print("H_x subdegrees on X:",sorted(cx[cx>0]),flush=True)
assert sorted(cx[cx>0]) == [1,10,80,640,1024]
M = np.zeros((nx,nx),dtype=bool)
neigh = np.flatnonzero(np.isin(cx[lx],[10,80,640]))+1
for v in todo:
    M[v-1,T[v,neigh]-1] = True
assert np.array_equal(M,M.T)
del T

T,todo = transversal(Y)
ly = stabilizer_orbits(Y,T,todo)[Y:]
orbits = [np.flatnonzero(ly==j) for j in np.unique(ly) if j!=ly[0]]
print("H_y subdegrees on Y:",sorted([1]+list(map(len,orbits))),flush=True)
assert np.count_nonzero(ly==ly[0])==1
orbits.sort(key=len,reverse=True)
# (A^2)_{y,X} = 780 - 50 A_{y,X}. Solve exactly for the neighbours in Y.
target = 780-50*B[0].astype(int)-M[:,B[0]].sum(axis=1)
weights = np.array([B[o].sum(axis=0) for o in orbits],dtype=int)
suffix = np.cumsum(weights[::-1],axis=0)[::-1]
solutions = []
def search(j,k,rem,chosen):
    if k==0:
        if np.all(rem==0):
            solutions.append(chosen)
        return
    if j==len(orbits) or np.any(rem>suffix[j]):
        return
    search(j+1,k,rem,chosen)
    if k>=len(orbits[j]) and np.all(rem>=weights[j]):
        search(j+1,k-len(orbits[j]),rem-weights[j],chosen+[j])
search(0,975,target,[])
print("Y-row solutions before graph checks:",len(solutions),flush=True)

A = np.zeros((n,n),dtype=bool)
A[0,1:Y] = A[1:Y,0] = True
A[1:Y,1:Y] = M
A[Y:,1:Y] = B
A[1:Y,Y:] = B.T
good = []
for sol in solutions:
    A[Y:,Y:] = False
    nbr = np.concatenate([orbits[j] for j in sol])+Y
    for v in todo:
        A[v,T[v,nbr]] = True
    if not np.array_equal(A,A.T) or not np.all(A.sum(axis=1)==1755):
        continue
    for v in (0,1,Y):
        expected = 780-50*A[v].astype(int)
        expected[v] = 1755
        if not np.array_equal(A[A[v]].sum(axis=0),expected):
            break
    else:
        good.append(A.copy())
print("Strongly regular completions:",len(good),flush=True)
assert good
del T

# An order-13 subgroup of H is Sylow in Ru. Its normalizer is
# transitive on the cosets it fixes, by Sylow conjugacy inside H.
aX = data["a"]
lookup = {r.tobytes():j for j,r in enumerate(np.packbits(B,axis=1))}
aY = np.array([lookup[r.tobytes()] for r in
               np.packbits(B[:,np.argsort(aX)],axis=1)],dtype=np.int16)
a = np.concatenate(([0],1+aX,Y+aY)).astype(np.int16)
ap = [I]
for j in range(13):
    ap.append(a[ap[-1]])
assert np.array_equal(ap[-1],I)
fixed = np.flatnonzero(a==I)
print("Fixed cosets of order-13 element:",fixed.tolist(),flush=True)
assert len(fixed)>1
reps = np.flatnonzero(np.min(ap[:13],axis=0)==I)
reps = np.setdiff1d(reps,fixed)

def extend(A,src,dst):
    # Every singleton adjacency signature has a forced image.
    u,v = np.array(src),np.array(dst)
    colors = np.zeros((2,n),dtype=np.int32)
    colors[0,u] = colors[1,v] = np.arange(1,len(u)+1)
    old = 0
    for step in range(12):
        def keys(i,anchors):
            bits = np.packbits(A[anchors].T,axis=1)
            return np.column_stack((colors[i].view(np.uint8).reshape(n,4),bits))
        raw = np.ascontiguousarray(np.vstack((keys(0,u),keys(1,v))))
        raw = raw.view(np.dtype((np.void,raw.shape[1]))).ravel()
        _,inv = np.unique(raw,return_inverse=True)
        colors = inv.reshape(2,n).astype(np.int32)
        m = int(colors.max())+1
        counts = np.bincount(colors[0],minlength=m)
        if not np.array_equal(counts,np.bincount(colors[1],minlength=m)):
            return None
        if m==n:
            t = np.argsort(colors[1])[colors[0]].astype(np.int16)
            return t if np.array_equal(A,A[np.ix_(t,t)]) else None
        one = np.flatnonzero(counts==1)
        if len(one)<=old:
            return None
        old = len(one)
        if len(one)>192:
            one = rng.choice(one,192,replace=False)
        index = np.empty((2,m),dtype=int)
        for i in (0,1):
            index[i,colors[i]] = I
        u,v = index[:,one]
    return None

found = False
for ai,A in enumerate(good):
    y = int(fixed[1])
    def signature(v,base,k):
        return tuple([int(A[base,v])]+[int(A[v,ap[(j*k)%13][v]]) for j in range(1,7)])
    hits = Counter(signature(v,0,1) for v in reps)
    seeds = sorted(reps,key=lambda v:hits[signature(v,0,1)])
    for k in range(1,13):
        targets = {}
        for w in reps:
            targets.setdefault(signature(w,y,k),[]).append(w)
        for seed in seeds[:32]:
            src = [0]+[int(ap[j][seed]) for j in range(13)]
            for w in targets.get(signature(seed,0,1),[]):
                dst = [y]+[int(ap[(k*j)%13][w]) for j in range(13)]
                t = extend(A,src,dst)
                if t is not None and np.array_equal(t[a],ap[k][t]):
                    assert t[0]==y
                    np.savez_compressed(folder/"ru.npz",A=A,S=S,t=t,a=a)
                    print("Outside generator found; completion, 13-power, anchors:",
                          ai,k,int(seed),int(w),flush=True)
                    found = True
                    break
            if found: break
        if found: break
    if found: break
print("Constructed full Rudvalis graph action:",found,flush=True)
```
