```python
from itertools import combinations, product
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix

def search(n):
    h = 2*n + 1
    # Positive letters have ranks 1..n; negation sends r to h-r.
    C = np.array(sorted(tuple(sorted(i if s else h-i for i,s in zip(a,sg)))
                        for a in combinations(range(1,n+1),3)
                        for sg in product((0,1), repeat=3)), dtype=np.int16)
    N = len(C)
    def signed(c):
        return tuple(int(r if r <= n else r-h) for r in c)
    idx = np.full((h,h,h), -1, dtype=np.int32)
    idx[tuple(C.T)] = np.arange(N)
    tail = np.array([[i for i in range(1,n+1) if i not in np.minimum(c,h-c)]
                     for c in C], dtype=np.int16).reshape(N,n-3)
    # Test the unsorted image of the entire minimal lift. Right multiplication
    # by the fixed w_0(J) makes exactly the same tests on maximal lifts.
    letters = np.arange(h, dtype=np.int16)
    row, col, ur, uc = [], [], [], []
    ids = np.arange(N, dtype=np.int32)
    for i in range(1,n+1):
        for j in [i] + [v for k in range(i+1,n+1) for v in (k,h-k)]:
            f = letters.copy()
            if i == j:
                f[i], f[h-i] = h-i, i
            else:
                f[[i,j,h-i,h-j]] = [j,i,h-j,h-i]
            raw = f[C]
            dest = idx[tuple(np.sort(raw,axis=1).T)]
            moves = dest != ids
            row.append(ids[moves]); col.append(dest[moves])
            ok = moves & (dest > ids) & (raw[:,0]<raw[:,1]) & (raw[:,1]<raw[:,2])
            if n>3:
                rt = f[tail]
                ok &= (rt[:,-1]<=n) & np.all(rt[:,1:]>rt[:,:-1],axis=1)
            ur.append(ids[ok]); uc.append(dest[ok])
    def sparse(r,c):
        r,c = np.concatenate(r),np.concatenate(c)
        return csr_matrix((np.ones(len(r),dtype=np.uint8),(r,c)),shape=(N,N))
    adj, up = sparse(row,col), sparse(ur,uc)
    assert np.all(adj.data==1) and np.all(adj.getnnz(axis=1)==6*n-12)
    assert np.all(up.data==1)
    assert (6*n-12)<256
    if n==5:
        def key(c): return idx[tuple(i if i>0 else h+i for i in c)]
        b,a = key((-4,-2,-1)),key((1,2,-3))
        ideal = np.all(C<=C[b],axis=1)
        deg = adj @ ideal.astype(np.uint8)
        print("seed D(B),D(A), upward maximal neighbors with D =",
              int(deg[b]),int(deg[a]),
              [(signed(C[y]),int(deg[y])) for y in up.getrow(a).indices if ideal[y]],
              "hidden (1,5,-3):",int(deg[key((1,5,-3))]),flush=True)
        assert deg[a]==deg[b]==17 and deg[key((1,4,-3))]==18
    preferred = (C[:,1]>n)
    tops = np.r_[ids[preferred],ids[~preferred]]
    counts = np.zeros(3,dtype=np.int64)
    for offset in range(0,N,48):
        bb = tops[offset:offset+48]
        ideal = np.ones((N,len(bb)),dtype=bool)
        for k in range(3):
            ideal &= C[:,k,None]<=C[bb,k]
        D = adj @ ideal.astype(np.uint8)
        target = D[bb,np.arange(len(bb))]
        pos = ideal & (D>target)
        assert np.all((D>=target) | ~ideal)
        visible = (up @ pos.astype(np.uint8)) != 0
        for j,b in enumerate(bb):
            counts[0] += ideal[:,j].sum()
            if not pos[:,j].any(): continue
            grid = np.zeros((h,h,h),dtype=bool)
            grid[tuple(C[pos[:,j]].T)] = True
            rev = grid[::-1,::-1,::-1]
            for k in range(3):
                np.logical_or.accumulate(rev,axis=k,out=rev)
            need = grid[tuple(C.T)] & ~pos[:,j]
            counts[1] += need.sum()
            fails = need & ~visible[:,j]
            counts[2] += fails.sum()
            if fails.any():
                a = np.flatnonzero(fails)[0]
                cc = np.flatnonzero(pos[:,j] & np.all(C>=C[a],axis=1))
                c = cc[np.argmax(D[cc,j])]
                print("FOUND n,A,B,C,D(A),D(B),D(C):",n,*map(signed,C[[a,b,c]]),
                      *map(int,D[[a,b,c],j]),flush=True)
                print("complete upward maximal neighbors and degrees:",
                      [(signed(C[y]),int(D[y,j])) for y in up.getrow(a).indices if ideal[y,j]],
                      flush=True)
                return True
    print("n, triples, intervals, zero-bottom intervals with positive defect above, failures:",
          n,N,*map(int,counts),flush=True)
    return False

start = monotonic()
for n in range(3,18):
    if search(n) or monotonic()-start>200: break
```
