```python
from itertools import combinations
from collections import Counter
import os, pickle
import numpy as np

path = "/tmp/line4-swap-2iywdcye"
with open(os.path.join(path, "screen.pkl"), "rb") as f:
    edges, rows, records = pickle.load(f)
n = 18
V = range(n)
F = (1 << n) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

U = np.arange(F+1, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(F+1)], dtype=np.int8)
union = np.zeros_like(U)
once = np.zeros_like(U)
for i,r in enumerate(rows):
    a = 1 << i
    union[a:2*a] = union[:a] | r
    once[a:2*a] = (once[:a] & ~r) | (r & ~union[:a])
def permcol(arr, ss):
    for a,b in ss:
        z = ((arr >> a) ^ (arr >> b)) & 1
        arr = arr ^ (z << a) ^ (z << b)
    return arr

tails = U[pc == 9]
tflag = [((tails >> i) & 1).astype(np.int8) for i in V]
nt = [pc[tails & r] for r in rows]  # original line adjacency is symmetric
q0 = sum(x*(1-t) for x,t in zip(nt,tflag))
assert max(q0) <= 36

def matching4(masks):
    masks = sorted((m for m in masks if m), key=int.bit_count)
    if len(masks) < 4:
        return False
    def go(i, used, k):
        if not k:
            return True
        if len(masks)-i < k:
            return False
        options = masks[i] & ~used
        while options:
            v = options & -options
            if go(i+1, used|v, k-1):
                return True
            options ^= v
        return go(i+1,used,k)
    return go(0,0,4)

def pmfixed(T,E,H):
    order = sorted((E[u]&H for u in bits(T)), key=int.bit_count)
    if not order[0]:
        return False
    match = {}
    def aug(i,seen):
        for v in bits(order[i]):
            if v in seen:
                continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v] = i
                return True
        return False
    return all(aug(i,set()) for i in range(9))

kept = []
summ = {t:Counter() for t in (1,2)}
first = {}
for ss,w,C,E,pm in records:
    t = len(ss)
    st = summ[t]
    if not pm:
        continue
    q = q0.copy()
    for a,b in ss:
        q += (nt[a]-nt[b])*(tflag[a]-tflag[b])
    ts = tails[q <= 8]
    st["q_masks"] += w*len(ts)
    if len(ts) == 0:
        continue
    # In a heavy-arc witness both shores have at least two vertices.
    # After removing 3 separator vertices this leaves 2..13 vertices on the tail shore.
    boundary = permcol(union,ss) & ~U
    ix = np.flatnonzero((pc>=2) & (pc<=13) & (pc[boundary]<=4))
    ys = permcol(once[ix],ss) & boundary[ix]
    plausible = [0]*n
    incoming = [sum(1<<u for u in V if C[u]>>v&1) for v in V]
    for v in V:
        us = ix[(ys>>v)&1 != 0]
        if len(us):
            inmask = int(np.bitwise_or.reduce(us & incoming[v]))
            for u in bits(inmask):
                plausible[u] |= 1<<v
    for u in V:
        bad = C[u] & ~plausible[u]
        if bad:
            ts = ts[((ts>>u & 1)==0) | ((ts & bad)==bad)]
    st["nontrivial_witness_masks"] += w*len(ts)
    ts2 = []
    for T in map(int,ts):
        H = F^T
        if not matching4([C[v]&T for v in bits(H)]):
            continue
        st["four_disjoint_reverse_crossings"] += w
        if not pmfixed(T,E,H):
            continue
        st["eligible_oriented_masks"] += w
        ts2.append(T)
    if ts2:
        kept.append((ss,w,ts2))
        st["kept_orbits"] += 1
        st["kept_bases"] += w
        first.setdefault(t,(ss,ts2[:5]))
print("Weighted orientation counts after successive necessary conditions:")
for t in (1,2):
    print(t, dict(summ[t]), "first", first.get(t))
with open(os.path.join(path,"orientations.pkl"),"wb") as f:
    pickle.dump(kept,f)
print("unweighted orientations for completion solver",sum(len(ts) for ss,w,ts in kept))
```
