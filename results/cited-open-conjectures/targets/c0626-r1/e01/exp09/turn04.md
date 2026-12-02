```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()
terms = [(1,0,0),(-1,0,1),(1,1,0),(-1,-1,1)]
@lru_cache(None)
def opts(B):
    E = {(0,0,0,0)}
    for (x,y,d),n in zip(terms,B):
        for _ in range(n):
            E |= {((a+x)%4,(b+y)%4,(c+d)%4,k+1) for a,b,c,k in E}
    return sorted(E)

C = [(a,b,c,7-a-b-c) for a in range(8) for b in range(8-a) for c in range(8-a-b)]
K = sorted(set.union(*(set(opts(c)) for c in C)))
inc = np.array([[k in opts(c) for c in C] for k in K],np.int16)
T = np.arange(4)
I = np.zeros((4,4,4,4,1),np.uint64)
for s in range(4): I[:,s,0,s,:] = 1

def step(old,B):
    new = np.zeros_like(old)
    cache = {}
    for x,y,d,k in opts(B):
        if (x,d) not in cache:
            cache[x,d] = np.roll(old[T,(-T-x)%4],d,axis=1)
        new[:,y] |= cache[x,d]<<k
    return new

def advance(cur,W,Q):
    for col in W.T:
        new = np.empty_like(cur)
        for i in np.unique(col):
            j = np.flatnonzero(col==i)
            new[...,j] = step(cur.take(j,axis=-1),Q[i])
        cur = new
    return cur

def loops(cur,k):
    return np.stack([((cur[:,s,0,s]>>k)&1)!=0 for s in range(4)],axis=1)

def close(cur,D,L=None):
    F = np.empty((cur.shape[-1],len(K)),np.int16)
    for j,(x,y,d,k) in enumerate(K):
        s = (-T-x)%4
        can = ((cur[T,s,(T-d)%4,y]>>(D-k))&1)!=0
        if L is not None:
            can &= L[:,y] | L[T,s]
        F[:,j] = can.any(axis=0)
    return (F@inc)!=0

def run(label,Q,suffix):
    g = len(Q)
    tail = np.array([[(n//g**i)%g for i in range(suffix)]
                     for n in range(g**suffix)],np.uint8)
    unresolved = []
    nwords = ncases = singles_failed = zeros = 0
    for pre in product(range(g),repeat=8-suffix):
        cur = I
        for i in pre: cur = step(cur,Q[i])
        for _ in range(suffix):
            cur = np.concatenate([step(cur,b) for b in Q],axis=-1)
        L = loops(cur,24)
        empty = (((cur[T,(-T)%4,T,0]>>28)&1)!=0) & (L[:,0] | L[T,(-T)%4])
        ix = np.flatnonzero(~empty.any(axis=0))
        nwords += len(tail)
        ncases += len(tail)*len(C)
        if len(ix):
            sub = cur.take(ix,axis=-1)
            missing = ~close(sub,28,L.take(ix,axis=-1))
            weak = np.flatnonzero(missing.any(axis=1))
            if len(weak):
                ordinary = close(sub.take(weak,axis=-1),28)
                zeros += int(np.count_nonzero(~ordinary))
                if zeros:
                    i,j = np.argwhere(~ordinary)[0]
                    print("ZERO m=1 blocks, defect:",
                          [Q[n] for n in pre+tuple(tail[ix[weak[i]]])],C[j],flush=True)
                    return
                mask = missing[weak]
                words = np.column_stack((np.tile(pre,(len(weak),1)),tail[ix[weak]])).astype(np.uint8)
                singles_failed += int(mask.sum())
                unresolved.append((words,np.packbits(mask,axis=1)))
        if time.monotonic()-start>210: break
    print(label,"m=1 motifs,tests,zeros,not settled for all m by a one-period endpoint loop:",
          nwords,ncases,zeros,singles_failed,"seconds",round(time.monotonic()-start,1),flush=True)
    if not unresolved: return
    W = np.concatenate([w for w,_ in unresolved])
    masks = np.concatenate([v for _,v in unresolved])
    done = checked = z2 = pending = 0
    samples = []
    for lo in range(0,len(W),128):
        ws = W[lo:lo+128]
        active = np.unpackbits(masks[lo:lo+128],axis=1).astype(bool)
        one = advance(np.repeat(I,len(ws),axis=-1),ws,Q)
        two = advance(one,ws,Q)
        L1,L2 = loops(one,24),loops(two,48)
        # m=1 was verified. A one-period extension at m=2 suffices;
        # alternatively both parity classes can use a two-period extension.
        active &= ~close(two,52,L1)
        ix = np.flatnonzero(active.any(axis=1))
        if len(ix):
            a,b,l = one.take(ix,axis=-1),two.take(ix,axis=-1),L2.take(ix,axis=-1)
            active[ix] &= ~(close(a,28,l)&close(b,52,l))
        ix = np.flatnonzero(active.any(axis=1))
        if len(ix):
            ordinary = close(two.take(ix,axis=-1),52)
            zz = (~ordinary)&active[ix]
            z2 += int(zz.sum())
            if z2:
                i,j = np.argwhere(zz)[0]
                print("ZERO m=2 blocks, defect:",[Q[n] for n in ws[ix[i]]],C[j],flush=True)
                return
            pending += int(active.sum())
            if len(samples)<3:
                i,j = np.argwhere(active)[0]
                samples.append(([Q[n] for n in ws[i]],C[j]))
        checked += int(np.unpackbits(masks[lo:lo+128],axis=1).sum())
        done += len(ws)
        if time.monotonic()-start>240: break
    print(label,"second stage weak motifs processed/total, weak cases processed, m=2 zeros,"
          " still lacking all-rank certificate among processed, samples:",
          done,len(W),checked,z2,pending,samples,"seconds",round(time.monotonic()-start,1),flush=True)

run("balanced",[(a,a,3-a,3-a) for a in range(4)],5)
run("all two-type triple blocks",
    [tuple(3*int(i in ij) for i in range(4)) for ij in combinations(range(4),2)],4)
```
