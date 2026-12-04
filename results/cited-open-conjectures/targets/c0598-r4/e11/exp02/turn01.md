```python
from itertools import combinations, combinations_with_replacement, permutations, product, groupby
from collections import Counter
import numpy as np

E = [(a, b) for a, b in combinations(range(6), 2) if a//2 != b//2]
eidx = {e:i for i,e in enumerate(E)}
def adjacent(i, j):
    return i < 12 and j < 12 and set(E[i]).isdisjoint(E[j])

def path6(A):
    if sorted(m.bit_count() for m in A) != [1,1,2,2,2,2]:
        return False
    seen = 1
    while True:
        t = seen
        for i in range(6):
            if seen >> i & 1:
                t |= A[i]
        if t == seen:
            return t == 63
        seen = t

def oldgraph(s):
    return [sum(1<<j for j,b in enumerate(s) if adjacent(a,b)) for a in s]

# A P6 without the gateway cannot use both false twins: P6 has no false twins.
core_paths = sum(path6(oldgraph(s)) for s in combinations(range(12),6))
assert core_paths == 0
# For paths through gateway x, the five other vertices can include v (type 12).
# Mark precisely those ternary boxes admitting a realization of their incidences.
legal = np.ones((3,)*12, dtype=bool)
patterns = [sum(1<<i for i in s) for k in (1,2) for s in combinations(range(5), k)]
boxes = set()
for s in combinations_with_replacement(range(13),5):
    runs = [(a,len(list(g))) for a,g in groupby(s)]
    if any(n > (1 if a == 12 else 2) for a,n in runs):
        continue
    base = oldgraph(s)
    for m in patterns:
        if s[-1] == 12 and not (m & 16):
            continue
        if not path6([b | (((m>>i)&1)<<5) for i,b in enumerate(base)] + [m]):
            continue
        pos, box = 0, []
        for a,n in runs:
            k = ((m>>pos) & ((1<<n)-1)).bit_count()
            if a < 12:
                box.append((a,k,2-n+k))
            pos += n
        boxes.add(tuple(box))
for box in boxes:
    ix = [slice(None)]*12
    for a,l,h in box:
        ix[a] = slice(l,h+1)
    legal[tuple(ix)] = False

grid = np.arange(3**12, dtype=np.int32).reshape(legal.shape)
canon = grid.copy()
for p in permutations(range(3)):
    for flip in product(range(2),repeat=3):
        q = [2*p[i//2]+((i%2)^flip[i//2]) for i in range(6)]
        axes = [eidx[tuple(sorted((q[a],q[b])))] for a,b in E]
        np.minimum(canon,grid.transpose(axes),out=canon)
reps, weights = np.unique(canon[legal],return_counts=True)
print("core P6, forbidden boxes, P6-free ternary masks (including empty), core orbits:",
      core_paths,len(boxes),int(legal.sum()),len(reps),flush=True)

H = (1<<24)-1
HC = [(1<<i) | sum(1<<j for j in range(24) if adjacent(i//2,j//2)) for i in range(24)]
lut = np.zeros((3,256),dtype=np.uint32)
for k in range(3):
    for m in range(1,256):
        b = m & -m
        lut[k,m] = int(lut[k,m-b]) | HC[8*k+b.bit_length()-1]

def confined(t):
    m = sum(((1<<n)-1)<<(2*i) for i,n in enumerate(t))
    # Cops range over all 26 vertices, robber only over the 24 core vertices.
    cl = [b | (((m>>i)&1)<<24) for i,b in enumerate(HC)] + [m|(3<<24),3<<24]
    N = [[j for j in range(26) if b>>j&1] for b in cl]
    c = np.array(cl,dtype=np.uint32)
    W = H & ~(c[:,None] | c[None,:])
    steps = 0
    while True:
        reach = lut[0,W&255] | lut[1,(W>>8)&255] | lut[2,(W>>16)&255]
        one = np.stack([np.bitwise_and.reduce(reach[js,:],axis=0) for js in N])
        both = np.stack([np.bitwise_and.reduce(one[:,js],axis=1) for js in N],axis=1)
        V = W & both
        if np.array_equal(V,W):
            return int(W[24,24]),steps
        steps += 1
        W = V

failed = []
hist, clear = Counter(), Counter()
for r,w in zip(reps,weights):
    t = tuple(map(int,np.unravel_index(int(r),legal.shape)))
    row,steps = confined(t)
    if row:
        failed.append((''.join(map(str,t)),int(w),row))
        hist[(sum(t),t.count(1))] += int(w)
    else:
        clear[steps] += int(w)
print("cleared by fixed-point depth:",sorted(clear.items()))
print("nonempty (x,x) fixed row: orbits, ternary masks:",len(failed),sum(w for _,w,_ in failed))
print("failure counts by (mask size, split twin classes):",sorted(hist.items()))
print("failing orbit representatives (lex edge order, 0/1/2 twins, orbit size, row mask), first 140:",
      failed[:140])
```
