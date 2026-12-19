```python
import math
from itertools import permutations, combinations
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def core_classes(r):
    d, m, q = r+1, 8-r, 3**r
    p = 3**np.arange(r, dtype=np.int32)
    coords = np.arange(q, dtype=np.int32)[:, None] // p % 3
    bary = np.column_stack((coords, (1-coords.sum(1)) % 3))
    basis = np.append(p, 0).astype(int)
    perms = np.array(list(permutations(range(d))))
    action = (bary[:, perms[:, :r]] @ p).T
    exchange = np.zeros((d,q,q), dtype=np.int16)
    for i in range(d):
        for x in np.flatnonzero(bary[:,i]):
            a = bary[:,i]*bary[x,i] % 3
            new = (bary-a[:,None]*bary[x]) % 3
            new[:,i] = a
            exchange[i,x] = new[:,:r] @ p
    pos = np.arange(m)
    binom = np.array([[math.comb(t+j,j+1) for t in range(q)] for j in pos])
    def rank_rows(rows):
        return binom[pos,np.sort(rows,axis=1)].sum(1)
    n = math.comb(q+m-1,m)
    marked = np.full(n,-1,dtype=np.int32)
    reps = []
    for k in range(n):
        if marked[k] >= 0:
            continue
        x = np.empty(m,dtype=int)
        for j in reversed(range(m)):
            x[j] = np.searchsorted(binom[j],k,side="right")-1
            k -= binom[j,x[j]]
        assert k == 0
        marked[rank_rows(action[:,x])] = len(reps)
        reps.append(x)
    edges = []
    for x in reps:
        ii,jj = np.nonzero(bary[x].T)
        maps = exchange[ii,x[jj]]
        dest = maps[:,x]
        dest[np.arange(len(ii)),jj] = maps[np.arange(len(ii)),basis[ii]]
        edges.append(marked[rank_rows(dest)])
    src = np.repeat(np.arange(len(reps)),[len(e) for e in edges])
    graph = coo_matrix((np.ones(len(src),dtype=np.int8),(src,np.concatenate(edges))),
                       shape=(len(reps),len(reps))).tocsr()
    nc,comp = connected_components(graph,directed=False)
    _,idx = np.unique(comp,return_index=True)
    assert nc == [1,11,94,473,880,473][r]
    return [tuple(map(int,np.append(basis,reps[i]))) for i in idx]

p = 3**np.arange(5)
v = np.arange(243)[:,None] // p % 3
add = (((v[:,None,:]+v[None,:,:])%3) @ p).astype(np.int16)
neg = ((-v%3) @ p).astype(np.int16)
minus = neg[add]

def layers(seq):
    a = np.zeros((19,243),dtype=bool)
    a[0,0] = True
    for i,x in enumerate(seq):
        a[1:i+2] |= a[:i+1,add[neg[x]]]
    return a

tri = list(combinations(range(21),3))
bits = {s:1<<i for i,s in enumerate(tri)}
through = [sum(bits[s] for s in tri if i in s) for i in range(21)]
full = (1<<len(tri))-1
disj = [full ^ (through[i]|through[j]|through[k]) for i,j,k in tri]
def two(m):
    if not m or not m&(m-1):
        return False
    while m:
        b = m & -m
        m ^= b
        if disj[b.bit_length()-1] & m:
            return True
    return False

def packing_tables(s):
    base = sum(bits[i,j,k] for i,j,k in combinations(range(18),3)
               if minus[s[i],s[j]] == s[k])
    one = [[0]*243 for _ in range(3)]
    both = [[0]*243 for _ in range(3)]
    for i,j in combinations(range(18),2):
        x = minus[s[i],s[j]]
        for k in range(3):
            one[k][x] |= bits[i,j,18+k]
    for k,(u,w) in enumerate(combinations(range(18,21),2)):
        for i,x in enumerate(s):
            both[k][x] |= bits[i,u,w]
    return base,one,both

grand = np.zeros(7,dtype=np.int64)
examples = []
patterns = Counter()
for r in range(6):
    totals = np.zeros(7,dtype=np.int64)
    bypack = Counter()
    for c in core_classes(r):
        totals[0] += 1
        s = tuple(x for x in c for _ in range(2))
        a = layers(s)
        if a[15,0]:
            continue
        totals[1] += 1
        h = np.flatnonzero(~a[14,neg])
        pair = ~a[13,minus]
        end = ~a[12,minus]
        base,one,both = packing_tables(s)
        bp = 2 if two(base) else int(bool(base))
        n = live = 0
        # The lexicographically least sorted extension under maps fixing the
        # current span sends its first outside point to the next unit vector.
        for x in h[h<=3**r]:
            r1 = r+int(x==3**r)
            yy = h[(x<=h)&(h<=3**r1)&pair[x,h]]
            if not len(yy):
                continue
            r2 = r1+(yy==3**r1)
            valid = ((yy[:,None]<=h)&(h<=np.power(3,r2)[:,None])&
                     pair[x,h]&pair[yy[:,None],h]&end[add[x,yy][:,None],h])
            iy,iz = np.nonzero(valid)
            n += len(iy)
            if bp == 2:
                continue
            bx = base|one[0][x]
            for y,z in zip(yy[iy],h[iz]):
                m = (bx|one[1][y]|one[2][z]|both[0][minus[x,y]]|
                     both[1][minus[x,z]]|both[2][minus[y,z]])
                if minus[x,y] == z:
                    m |= bits[18,19,20]
                if not two(m):
                    live += 1
                    patterns[r,int(bool(m)),len(set((*c,x,y,z)))] += 1
                    if len(examples)<12:
                        examples.append((r,c,tuple(map(int,(x,y,z))),m.bit_count()))
        totals[2:] += [int(n>0),n,n if bp==2 else 0,int(live>0),live]
        bypack[bp] += n
    grand += totals
    print("rank",r,"cores,15-free cores,extendible cores,15-free extensions,"
          "already packed in core,live cores,live extensions:",
          totals.tolist(),"15-free extensions by core packing:",dict(bypack),flush=True)
print("totals",grand.tolist())
print("live by (rank,exists 3-sum,support size)",sorted(patterns.items()))
print("examples (rank,core,extras,indexed 3-sum count); base-3 little endian:",examples)
```
