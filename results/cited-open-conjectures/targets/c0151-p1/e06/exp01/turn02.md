```python
from itertools import combinations
from functools import lru_cache
import numpy as np
import networkx as nx

# Split the simplex by weight order. Its rays are the indicators of
# successive prefixes. For a fixed Y it suffices to check the margin
# bilinear form on every pair of prefix rays, including identical rays.
names = ("G@vnno","GF~nfK","GXJGn{","G^TmT[","GhNvS{","GhUkf{","GnTNL{","GpUKf{")
P = np.array([(6,0,0),(0,6,0),(0,0,6),(0,3,3),(3,0,3),(3,3,0),(2,2,2)],
             dtype=np.int16)
# 12Y for the Gram of P/6 - (1/3,1/3,1/3).
assert np.all((P@P.T)%3 == 0)
Y = (P@P.T)//3 - 4
M0, M1 = 64-Y**2, 64-(12+Y)**2
assert np.all(M0 >= M1)  # all spanning edge deletions inherit certificates

# Enumerate palette assignments up to permutations of the three colors.
a = np.empty((1,0),dtype=np.uint8)
keys = np.zeros((1,3),dtype=np.int64)
for i in range(8):
    old, j = np.indices((len(a),7)).reshape(2,-1)
    k = 8*keys[old]+P[j]
    ok = (k[:,0]>=k[:,1]) & (k[:,1]>=k[:,2])
    a = np.column_stack((a[old[ok]],j[ok].astype(np.uint8)))
    keys = k[ok]
del keys, k, old, j, ok
print("palette assignments modulo colors:",len(a),flush=True)

rng = np.random.default_rng(8143)
members = [tuple(i for i in range(8) if S>>i&1) for S in range(256)]
def ordered_cover(g):
    # First check the full-prefix self-pair exactly, before storing any
    # large tables. Positive values are slack, not spectral lower bounds.
    total = sum(M0[a[:,i],a[:,i]] for i in range(8))
    for i,j in combinations(range(8),2):
        tab = M1 if g.has_edge(i,j) else M0
        total += 2*tab[a[:,i],a[:,j]]
    good = np.flatnonzero(total>=0)
    if not len(good):
        return 0, 0, 0, tuple(range(8)), None
    ids = good
    if len(ids)>5000:
        best = ids[np.argsort(total[ids],kind="stable")[-1000:]]
        ids = np.union1d(best,rng.choice(ids,4000,replace=False))
    h = a[ids]
    N = len(h)
    # row[S,j] = sum_{i in S} M[i,j], for all candidate certificates.
    m = np.empty((8,8,N),dtype=np.int16)
    for i in range(8):
        for j in range(8):
            m[i,j] = (M1 if g.has_edge(i,j) else M0)[h[:,i],h[:,j]]
    row = np.zeros((256,8,N),dtype=np.int16)
    for S in range(1,256):
        b = S&-S
        row[S] = row[S^b] + m[b.bit_length()-1]
    @lru_cache(None)
    def passmask(S,T):
        z = sum(row[T,i] for i in members[S])
        return int.from_bytes(np.packbits(z>=0,bitorder="little").tobytes(),"little")
    miss = None
    example = None
    def dfs(order,prefixes,S,pool):
        nonlocal miss, example
        if not pool:
            if miss is None:
                miss = order + members[255^S]
            return 0
        if S==255:
            if example is None:
                ix = (pool&-pool).bit_length()-1
                example = (order,tuple(map(int,h[ix])),int(total[ids[ix]]))
            return 1
        count = 0
        for i in members[255^S]:
            T = S | 1<<i
            p = pool & passmask(T,255) & passmask(T,T)
            for R in prefixes:
                if not p:
                    break
                p &= passmask(R,T)
            count += dfs(order+(i,),prefixes+(T,),T,p)
        return count
    ncert = dfs((),(),0,(1<<N)-1)
    passmask.cache_clear()
    return len(good),N,ncert,miss,example

for name in names:
    g = nx.from_graph6_bytes(name.encode())
    good,tested,closed,miss,example = ordered_cover(g)
    print(name,"uniform-admissible",good,"used",tested,
          "exactly covered orders",closed,"/ 40320",
          "first unresolved",miss,"example (order,palette,full margin)",example,flush=True)
```
