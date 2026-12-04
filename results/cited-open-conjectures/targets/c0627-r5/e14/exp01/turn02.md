```python
import numpy as np
from itertools import combinations

p = 4**np.arange(5)
ids = np.arange(1024)
G = (ids[:, None] // p) % 4
lo = 0x155
def add(x, y):
    return x ^ y ^ (((x & y) & lo) << 1)
neg = ids ^ ((ids & lo) << 1)
plus = add(ids[:, None], ids)
minus = add(ids[:, None], neg)
def masks(rows):
    return [int.from_bytes(r, "little") for r in np.packbits(rows, axis=1, bitorder="little")]
def bits(row):
    return int.from_bytes(np.packbits(row, bitorder="little"), "little")

# Split the 14 extras into nine inside and five DISTINCT outside, with
# at least seven DISTINCT inside. Achieve this by taking one copy from
# as many doubled values as possible when choosing the five outside.
print("w u | anchors | anchored singles,pairs | anchors with outside 4-core,5-clique | max inside-domain after pair")
for w,u in [(2,0),(2,4),(4,0),(2,15),(4,1),(2,12),(4,16),(2,28)]:
    v = (np.arange(5)<w) + 2*((u>>np.arange(5))&1)
    t = np.arange(4)[:,None]
    base = t + ((-G[None,:,:] - t[:,:,None]*v)%4).sum(axis=2)
    def hit(j,L):
        z = L-j-base
        return ((0<=z)&(z<=3)).any(axis=0)
    H = np.array([~(hit(j,4)|hit(j,20)) for j in range(15)])
    D = H[1].copy()
    D[[0,*p,int(v@p)]] = False
    for j in range(1,14):
        Y = np.flatnonzero(H[j])
        D &= H[j+1][plus[:,Y]].any(axis=1)
    db = bits(D)
    P = {j:masks(H[j][plus]) for j in (2,3)}
    M = {j:masks(H[j][minus]) for j in (8,9,10)}
    ns = ne = nc = nk = largest = 0
    anchors = np.flatnonzero(H[9]).tolist()
    for a in anchors:
        I0 = db & M[8][a]
        Y = np.flatnonzero(D & H[10][plus[a]]).tolist()
        I = {y:I0 & P[2][y] & M[9][add(a,y)] for y in Y}
        Y = [y for y in Y if I[y].bit_count() >= 7]
        ns += len(Y)
        adj = [0]*len(Y)
        for i,k in combinations(range(len(Y)),2):
            b,c = Y[i],Y[k]
            s = add(b,c)
            z = add(a,s)
            if not H[2,s] or not H[11,z]:
                continue
            n = (I[b] & I[c] & P[3][s] & M[10][z]).bit_count()
            largest = max(largest,n)
            if n >= 7:
                adj[i] |= 1<<k
                adj[k] |= 1<<i
                ne += 1
        C = (1<<len(Y))-1
        while C:
            C1 = sum(1<<i for i in range(len(Y)) if (C>>i)&1 and (adj[i]&C).bit_count()>=4)
            if C1 == C:
                break
            C = C1
        if not C:
            continue
        nc += 1
        def clique(S,need):
            if need == 1:
                return bool(S)
            while S.bit_count() >= need:
                b = S & -S
                S ^= b
                if clique(S & adj[b.bit_length()-1], need-1):
                    return True
            return False
        nk += int(clique(C,5))
    print(w,u,"|",len(anchors),"|",ns,ne,"|",nc,nk,"|",largest,flush=True)
```
