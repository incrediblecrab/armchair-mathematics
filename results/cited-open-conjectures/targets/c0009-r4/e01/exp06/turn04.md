```python
from itertools import product, combinations, accumulate
from functools import lru_cache
from collections import Counter
from math import prod
import numpy as np

def cliques(sizes, k):
    out = np.zeros((sum(sizes), k), dtype=np.uint32)
    end = 0
    for s in sizes:
        end += s
        for i in range(end-s, end):
            out[i] = (1 << end) - (1 << (i+1))
    return out

def redmax(rows):
    n, k = rows.shape
    col = np.ones((n,k), dtype=np.uint8)
    best = np.ones(k, dtype=np.uint8)
    for i in range(n-2,-1,-1):
        row = np.ones(k, dtype=np.uint8)
        for j in range(i+1,n):
            edge = (rows[i] & (1 << j)) != 0
            low = np.where(edge,col[j]+1,1)
            high = np.where(edge,row+1,1)
            np.maximum(row,low,out=row)
            np.maximum(col[j],high,out=col[j])
        np.maximum(best,row,out=best)
    return np.maximum(best,col.max(axis=0))

@lru_cache(None)
def options(p,q,b,cap):
    bands = [None]+[(l,h) for l in range(1-p,q) for h in range(l,q)]
    full = (1 << q)-1
    blue = np.zeros((len(bands),p), dtype=np.uint32)
    for t,band in enumerate(bands):
        for x in range(p):
            mask = sum(1 << y for y in range(q)
                       if band is not None and band[0] <= y-x <= band[1])
            blue[t,x] = mask if b == 3 else full ^ mask
    rows = cliques((p,q),len(bands))
    rows[:p] |= ((full ^ blue) << p).T
    keep = np.flatnonzero(redmax(rows) <= cap)
    blue = blue[keep]
    im = np.zeros((len(keep),1 << p),dtype=np.uint32)
    for m in range(1,1 << p):
        bit = m & -m
        im[:,m] = im[:,m^bit] | blue[:,bit.bit_length()-1]
    return [bands[t] for t in keep],blue,im

def direct(a,b,n,cap,s,bands):
    starts = (0,*accumulate(s))
    blocks = [range(i,j) for i,j in zip(starts,starts[1:])]
    red = {e for block in blocks for e in combinations(block,2)}
    for t,band in enumerate(bands):
        for u,v in product(blocks[t],blocks[t+1]):
            delta = (v-starts[t+1])-(u-starts[t])
            inside = band is not None and band[0] <= delta <= band[1]
            if inside == (b == 4):
                red.add((u,v))
    paths = [seq for seq in product(*blocks) if all(e not in red for e in zip(seq,seq[1:]))]
    closing = {(seq[0],seq[-1]) for seq in paths}
    red |= closing
    cycles = sum((seq[0],seq[-1]) not in red and all(e not in red for e in zip(seq,seq[1:]))
                 for seq in combinations(range(n),b))
    counts = {}
    for k in sorted({a,cap,cap+1}):
        order = [t//2 if t%2 == 0 else k-1-t//2 for t in range(k)]
        orientations = (order,[k-1-v for v in order])
        edges = [[tuple(sorted(e)) for e in zip(o,o[1:])] for o in orientations]
        cnt = [0,0]
        for seq in combinations(range(n),k):
            for d,pat in enumerate(edges):
                cnt[d] += all((seq[i],seq[j]) in red for i,j in pat)
        counts[k] = tuple(cnt)
    assert cycles == 0 and sum(counts[cap]) and not sum(counts[cap+1])
    return len(paths),len(closing),cycles,counts

def classify(a,b,n,cap):
    # Include every clique size through the established optimum, not just
    # through a-1. Classify extremizers by the actual use of forced closure.
    tally,small = Counter(),Counter()
    witness = {}
    raw = 0
    for s in product(range(1,cap+1),repeat=b):
        if sum(s) != n:
            continue
        starts = (0,*accumulate(s))
        pairs = [options(p,q,b,cap) for p,q in zip(s,s[1:])]
        dims = tuple(len(p[0]) for p in pairs)
        raw += prod(1+(u+v-1)*(u+v)//2 for u,v in zip(s,s[1:]))
        full = (1 << s[-1])-1
        for lo in range(0,prod(dims),8192):
            ix = list(np.unravel_index(np.arange(lo,min(lo+8192,prod(dims))),dims))
            reach = pairs[0][1][ix[0]]
            for d in range(1,b-1):
                reach = pairs[d][2][ix[d][:,None],reach]
            if s[0]+s[-1] > cap:
                keep = np.any(reach != full,axis=1)
                reach = reach[keep]
                ix = [k[keep] for k in ix]
            if not len(reach):
                continue
            outer = cliques((s[0],s[-1]),len(reach))
            outer[:s[0]] |= (reach << s[0]).T
            keep = redmax(outer) <= cap
            reach = reach[keep]
            ix = [k[keep] for k in ix]
            if not len(reach):
                continue
            rows = cliques(s,len(reach))
            rows[:s[0]] |= (reach << starts[-2]).T
            for d in range(b-1):
                cross = ((1 << s[d+1])-1) ^ pairs[d][1][ix[d]]
                rows[starts[d]:starts[d+1]] |= (cross << starts[d+1]).T
            M = redmax(rows)
            for k in np.flatnonzero(M <= cap):
                assert M[k] == cap
                used = sum(int(m).bit_count() for m in reach[k])
                missing = s[0]*s[-1]-used
                kind = 'empty' if not used else 'full' if not missing else 'partial'
                tally[kind] += 1
                if max(s) < cap:
                    small[kind] += 1
                key = (max(s)<cap,min(used,missing),used)
                if kind not in witness or key > witness[kind][0]:
                    witness[kind] = key,s,tuple(pairs[d][0][ix[d][k]] for d in range(b-1))
    print((a,b,n),"optimum",cap,"raw tuples at this cap",raw,
          "optimal tuples by closure",dict(tally),"all cliques strictly below optimum",dict(small),flush=True)
    tag = 'partial' if 'partial' in witness else 'full'
    _,s,bands = witness[tag]
    print(tag,"extremizer sizes and bands",s,bands,
          "(blue transversal paths, forced red pairs, blue cycle subsets, red (id,ref) counts by order)",
          direct(a,b,n,cap,s,bands),flush=True)

classify(9,3,20,10)
classify(7,4,21,7)
```
