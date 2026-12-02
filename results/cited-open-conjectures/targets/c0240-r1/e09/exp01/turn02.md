```python
from itertools import combinations_with_replacement
from collections import Counter
from math import gcd
import numpy as np

# Three non-full runs, with no full cycle. Every source maps injectively,
# preserving its three-sum equalities, to a max-min-gap vertex as in run 1.
# At that vertex n divides a 3x3 determinant. Its maximum is attained on
# three rows from 3*(P-P), by multilinearity. Modulo the normalized step
# q the two starts generate Z/q, so q divides a nonzero offset minor, <=9.
# Sweep the whole resulting box, not just its rigid points.
def template(lens):
    return [(a,int(i==1),int(i==2)) for i,l in enumerate(lens) for a in range(l)]

def rowset(P,k):
    S = {tuple(map(sum,zip(*t))) for t in combinations_with_replacement(P,k)}
    return sorted({tuple(a-b for a,b in zip(u,v)) for u in S for v in S if u>v})

def detbound(P):
    V = np.array(rowset(P,1), dtype=np.int64)
    C = np.cross(V[:,None,:],V[None,:,:]).reshape(-1,3)
    return 27*int(np.max(np.abs(C@V.T))), 9*int(np.max(np.abs(C[:,0])))

sub = np.arange(512)
pop = np.array([int(x).bit_count() for x in sub])
below = (sub[None,:] & sub[:,None]) == sub[None,:]
def core(n,D):
    # First use a union bound, then compute exact closed neighborhoods
    # inside the nine translates through a common point of the anchor.
    if len(set(D))!=9:
        return -1
    I = {}
    for i,a in enumerate(D):
        for b in D:
            s = (a-b)%n
            I[s] = I.get(s,0) | 1<<i
    w = below[list(I.values())].sum(axis=0)
    live = w>=3
    live[0] = True
    while True:
        L = int(live.sum())
        keep = live & (w*(L-(1<<pop))+(1<<pop)>512)
        keep[0] = True
        if not (keep & (pop>=3)).any():
            return 0
        if np.array_equal(keep,live): break
        live = keep

    # Translates with the same set of points may be counted twice above,
    # never below. W[z] encodes all shifts whose host contains 0 and z.
    H = [tuple((a-b)%n for a in D) for b in D]
    U = {}
    labeled = []
    for h in H:
        masks = [0]*512
        for i,x in enumerate(h):
            for j in range(1<<i):
                masks[(1<<i)+j] = masks[j] | (1<<x)
        labeled.append(masks)
    for i,ls in enumerate(labeled):
        for z in ls:
            U[z] = U.get(z,0) | (1<<i)
    while True:
        alive = np.flatnonzero(live).tolist()
        buckets = [{ls[j] for j in alive} for ls in labeled]
        pools = {}
        keep = live.copy()
        for j in alive:
            if not j: continue
            i = (j&-j).bit_length()-1
            wj = U[labeled[i][j]]
            if wj not in pools:
                pool = set()
                for b in range(9):
                    if wj>>b&1:
                        pool.update(buckets[b])
                pools[wj] = len(pool)
            if pools[wj]<=512:
                keep[j] = False
        if not (keep & (pop>=3)).any(): return 0
        if np.array_equal(keep,live): return int(keep.sum())
        live = keep

def census(lens):
    P = template(lens)
    rows = rowset(P,2)
    N,Q = detbound(P)
    assert Q == 9
    # Same labeled pair-sum signature means identical anchored hosts
    # through 0, including their point identifications and local labels.
    # Thus core() has the same result. Pack each signature in uint64 words.
    nw = (len(rows)+63)//64
    parts = {}
    for i,(a,b,c) in enumerate(rows):
        parts.setdefault((b,c),[]).append((a,i//64,np.uint64(1<<(i%64))))
    cache = {}
    results = Counter()
    fail = Counter()
    examples = {}
    for n in range(25,N+1):
        axis = np.arange(n,dtype=np.int32)
        coords = np.arange(n*n)
        qs = [q for q in range(1,Q+1) if n%q==0]
        boxes = {q:np.zeros((n*n,nw),dtype=np.uint64) for q in qs}
        for (b,c),items in parts.items():
            val = ((b*axis[:,None]+c*axis[None,:])%n).ravel()
            perm = np.argsort(val,kind="stable")
            cut = np.searchsorted(val[perm],range(n+1))
            for q,box in boxes.items():
                for a,j,bit in items:
                    r = -a*q%n
                    ix = perm[cut[r]:cut[r+1]]
                    box[ix,j] |= bit
        for q,box in boxes.items():
            ix = coords if q==1 else coords[np.gcd(np.gcd(q,coords//n),coords%n)==1]
            vs = box.view(dtype=np.dtype((np.void,nw*8))).ravel()
            vals,first,cnts = np.unique(vs[ix],return_index=True,return_counts=True)
            for sig,idx,count in zip(vals,ix[first],cnts):
                key = bytes(sig)
                if key not in cache:
                    x,y = divmod(int(idx),n)
                    D = tuple((a*q+b*x+c*y)%n for a,b,c in P)
                    cache[key] = core(n,D)
                    if cache[key]>0:
                        examples[key] = (n,q,x,y,D,cache[key])
                res = cache[key]
                results[res] += int(count)
                if res>0: fail[key] += int(count)
    print("runs",lens,"(n,q) upper bounds",(N,Q),"pair signatures",len(cache),
          "models by result (-1=collision, 0=excluded, positive=local survivors)",
          sorted(results.items()),"unresolved signatures",len(fail),
          "examples",[(examples[k],v) for k,v in fail.most_common(3)],flush=True)

for L in [(7,1,1),(6,2,1),(5,3,1),(5,2,2),(4,4,1),(4,3,2),(3,3,3)]:
    census(L)
```
