```python
from itertools import permutations
from functools import lru_cache
from collections import Counter
import numpy as np

def affine_reps(q):
    p = 3**np.arange(q)
    dig = np.arange(3**q)[:,None] // p % 3
    wt = dig.sum(1)
    point = np.flatnonzero(wt % 3 == 1)
    add = (((dig[:,None]+dig) % 3) @ p).astype(np.int16)
    neg = ((-dig % 3) @ p).astype(np.int16)
    act = (dig[:,np.array(list(permutations(range(q))))] @ p).T.astype(np.int16)
    roots = list(map(int,p))
    keep = []
    def scan(extra, labels, stab, z, sizes, hasdup):
        xs = point[point >= (extra[-1] if extra else 0)]
        if len(stab) > 1:
            xs = xs[np.min(act[np.ix_(stab,xs)],0) == xs]
        forbid = set(labels) if hasdup else set()
        for i,u in enumerate(labels):
            forbid.update(map(int, neg[add[u,labels[:i]]]))
        xs = np.array([x for x in xs if x not in forbid], dtype=int)
        if not len(xs):
            return
        z1 = add[np.ix_(neg[xs], z)]
        z2 = add[np.ix_(xs, z)]
        good = ~((wt[z1]+sizes+1 == 15) | (wt[z2]+sizes+2 == 15)).any(1)
        if len(labels) == 9:
            keep.extend(tuple(extra)+(int(x),) for x in xs[good])
            return
        ns = np.concatenate((sizes,sizes+1,sizes+2))
        for i in np.flatnonzero(good):
            x = int(xs[i])
            scan(extra+[x], labels+[x], stab[act[stab,x]==x],
                 np.concatenate((z,z1[i],z2[i])), ns, hasdup or x in labels)
    scan([], roots, np.arange(len(act)), np.array([0]), np.array([0]), False)
    @lru_cache(None)
    def canon(xs):
        a = np.sort(act[:,xs], axis=1)
        return tuple(map(int,a[np.lexsort(a[:,::-1].T)[0]]))
    keys = {canon(xs) for xs in keep}
    todo = set(keys)
    reps, sizes = [], []
    while todo:
        root = min(todo)
        reps.append(root)
        todo.remove(root)
        stack, size = [root], 0
        while stack:
            xs = stack.pop()
            size += 1
            for i,u in enumerate(xs):
                for j in np.flatnonzero(dig[u]):
                    z = dig[list(xs)].copy()
                    z[i] = dig[p[j]]
                    v = z[:,j]*dig[u,j] % 3
                    z = (z-v[:,None]*dig[u]) % 3
                    z[:,j] = v
                    key = canon(tuple(sorted(map(int,z@p))))
                    assert key in keys
                    if key in todo:
                        todo.remove(key)
                        stack.append(key)
        sizes.append(size)
    print("rank",q,"presentations",len(keep),"frame classes",len(keys),
          "orbit sizes",dict(Counter(sizes)),"representatives",reps,flush=True)
    return reps

reps = {q:affine_reps(q) for q in (5,6)}
p = 3**np.arange(5)
V = np.arange(243)[:,None] // p % 3
neg = (-V % 3) @ p
plus = ((V[:,None]+V) % 3) @ p
Y = (np.arange(3**10)[:,None] // (3**np.arange(10)) % 3).astype(np.int16)
w = Y.sum(1)
b = Y[w % 3 == 0]
bp = (-b) % 3
baseh = (45-b.sum(1))//3
basehp = (45-bp.sum(1))//3
stats, pending = Counter(), []
for ci,xs in enumerate(reps[6]):
    R = V[np.array([1,3,9,27,81,243,*xs])%243]
    sums = ((Y @ R % 3) @ p)
    slow = neg[sums[w % 3 == 0]]
    support = (((b != 0) @ R % 3) @ p)
    kernel = np.flatnonzero(slow == 0)
    for short in range(10):
        H = {}
        for h in range(16):
            for flag in (0,1):
                mask = w == h
                if flag:
                    mask = mask & (Y[:,short] != 2)
                H[2*h+flag] = np.bincount(sums[mask], minlength=243) > 0
        @lru_cache(None)
        def blocked(k):
            holes1 = np.flatnonzero(~H[k//32])
            holes2 = np.flatnonzero(~H[k%32])
            return np.bincount(plus[np.ix_(holes1,holes2)].ravel(),
                               minlength=243) > 0
        f = (b[:,short] == 2).astype(int)
        g = (bp[:,short] == 2).astype(int)
        def works(i,ip,idx):
            h, j = baseh[idx]-i, basehp[idx]-ip
            shift = support[idx] if i == 0 else plus[support[idx],slow[idx]]
            target = neg[shift]
            keys = 32*(2*h+f[idx])+2*j+g[idx]
            out = np.empty(len(idx), dtype=bool)
            for k in np.unique(keys):
                use = keys == k
                out[use] = ~blocked(int(k))[target[use]]
            return out
        if works(0,0,kernel).any():
            stats["excluded by core"] += 1
            continue
        win = works(1,2,np.arange(len(b)))
        unresolved = np.flatnonzero(np.bincount(slow[win], minlength=243) == 0)
        stats["marked cores after core test"] += 1
        stats["residue triples excluded"] += 243-len(unresolved)
        stats["residue triples open"] += len(unresolved)
        pending.extend((ci,short,int(s)) for s in unresolved)
print("rank 6:",dict(stats))
print("open by class:",dict(Counter(c for c,_,_ in pending)),
      "first 20:",pending[:20])
```
