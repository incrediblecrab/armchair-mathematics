```python
import os, tempfile, math
from itertools import permutations
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

work = tempfile.mkdtemp(prefix="egz85-")
print("WORK", work, flush=True)

def core_classes(r):
    d, m, q = r+1, 8-r, 3**r
    p3 = 3**np.arange(r, dtype=np.int32)
    coords = np.arange(q, dtype=np.int32)[:, None] // p3 % 3
    bary = np.column_stack((coords, (1-coords.sum(1)) % 3))
    basis = np.append(p3, 0).astype(int)
    perms = np.array(list(permutations(range(d))))
    action = (bary[:, perms[:, :r]] @ p3).T
    exchange = np.zeros((d,q,q), dtype=np.int16)
    for i in range(d):
        for x in np.flatnonzero(bary[:,i]):
            a = (bary[:,i] * bary[x,i]) % 3
            new = (bary-a[:,None]*bary[x]) % 3
            new[:,i] = a
            exchange[i,x] = new[:,:r] @ p3
            assert exchange[i,x,x] == basis[i]

    pos = np.arange(m)
    binom = np.array([[math.comb(t+j,j+1) for t in range(q)] for j in pos])
    def rank_rows(rows):
        return binom[pos, np.sort(rows,axis=1)].sum(1)
    def unrank(k):
        x = np.empty(m,dtype=int)
        for j in reversed(range(m)):
            x[j] = np.searchsorted(binom[j],k,side="right")-1
            k -= binom[j,x[j]]
        assert k == 0
        return x
    n = math.comb(q+m-1,m)
    marked = np.full(n,-1,dtype=np.int32)
    reps = []
    for k in range(n):
        if marked[k] >= 0:
            continue
        x = unrank(k)
        orbit = rank_rows(action[:,x])
        marked[orbit] = len(reps)
        reps.append(x)
    edges = []
    for j,x in enumerate(reps):
        ii, jj = np.nonzero(bary[x].T)
        maps = exchange[ii,x[jj]]
        dest = maps[:,x]
        dest[np.arange(len(ii)),jj] = maps[np.arange(len(ii)),basis[ii]]
        edges.append(marked[rank_rows(dest)])
    src = np.repeat(np.arange(len(reps)),[len(e) for e in edges])
    dst = np.concatenate(edges)
    graph = coo_matrix((np.ones(len(src),dtype=np.int8),(src,dst)),
                       shape=(len(reps),len(reps))).tocsr()
    nc, comp = connected_components(graph,directed=False)
    _, idx = np.unique(comp,return_index=True)
    cores = np.array([np.append(basis,reps[i]) for i in idx], dtype=np.int16)
    print("rank, presentations, simplex orbits, affine core orbits:",
          r,n,len(reps),nc,flush=True)
    return cores

allcores = [core_classes(r) for r in range(6)]
cores = np.concatenate(allcores)
ranks = np.repeat(np.arange(6),list(map(len,allcores)))
p3 = 3**np.arange(5)
v = np.arange(243)[:,None] // p3 % 3
add = ((v[:,None,:]+v[None,:,:])%3) @ p3
neg = (-v%3) @ p3

def layers(core):
    a = np.zeros((19,243),dtype=bool)
    a[0,0] = True
    for i,x in enumerate(np.repeat(core,2)):
        a[1:i+2] |= a[:i+1,add[:,neg[x]]]
    return a[12:16]

A = np.array([layers(c) for c in cores])
keep = ~A[:,3,0]
print("without core 15-sum by rank:",sorted(Counter(ranks[keep]).items()),flush=True)
print("A12 hole counts for those cores:",
      sorted(Counter(map(int,(~A[keep,0]).sum(1))).items()),flush=True)
np.savez_compressed(os.path.join(work,"cores.npz"), cores=cores, ranks=ranks, A=A)
```
