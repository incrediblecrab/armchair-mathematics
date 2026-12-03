```python
from functools import lru_cache
from itertools import permutations, product
from collections import Counter
import os, tempfile
import numpy as np

# Polygon order: r0,...,rd, right junction, private outer vertices, left junction.
# d = 1 or 2 rim edges. A face mark optionally inserts a degree-three guard.
@lru_cache(None)
def triang(i, j):
    if j <= i + 1:
        return ((),)
    return tuple(tuple(sorted(L + R + ((i,k,j),)))
                 for k in range(i+1,j)
                 for L in triang(i,k) for R in triang(k,j))

pc = np.array([s.bit_count() for s in range(16)])
states = [(a,b,s) for a in range(3) for b in range(4)
          for s in range(16) if s & (1 << a)]
idx = np.full((3,4,16), -1, dtype=int)
for i,(a,b,s) in enumerate(states):
    idx[a,b,s] = i
assert len(states) == 96
left = np.array([i for i,(a,b,s) in enumerate(states) if a == 0])
left_b = np.array([states[i][1] for i in left])
compatible = np.array([[((states[i][2] | t).bit_count() >= 3)
                        for t in range(16)] for i in left])
perms = []
for pi in permutations(range(3)):
    p = pi + (3,)
    pm = [sum(1 << p[c] for c in range(4) if s & (1 << c)) for s in range(16)]
    perm = np.array([idx[p[a],p[b],pm[s]] for a,b,s in states])
    perms.append(np.ix_(perm[left],perm))

# Exact seam matrices first, with optional facial guards in canonical missing
# colors. This choice is WLOG: each of the guard's three neighbors then sees
# the other two corner colors and the guard's color.
def sectors(n,d):
    JR, JL = d+1, n-1
    private = list(range(JR+1,JL))
    colors = np.array([r + outer
                       for r in ([(0,1)] if d==1 else [(0,1,0),(0,1,2)])
                       for outer in product(range(4),repeat=n-d-1)],
                      dtype=np.uint8).T
    bits = np.array([1,2,4,8],dtype=np.uint8)[colors]
    for tid,faces in enumerate(triang(0,n-1)):
        neigh = [set() for _ in range(n)]
        for f in faces:
            for v in f:
                neigh[v].update(w for w in f if w!=v)
        base = [np.bitwise_or.reduce(bits[sorted(nb)],axis=0) for nb in neigh]
        fm = [np.bitwise_or.reduce(bits[list(f)],axis=0) for f in faces]
        for marks in range(1 << len(faces)):
            masks = base.copy()
            degree = [len(nb) for nb in neigh]
            good = np.ones(colors.shape[1],dtype=bool)
            for h,f in enumerate(faces):
                if (marks >> h) & 1:
                    good &= pc[fm[h]] == 3
                    for v in f:
                        masks[v] = masks[v] | (15 ^ fm[h])
                        degree[v] += 1
            for v in private:
                good &= pc[masks[v]] >= min(3,degree[v])
            dst = idx[colors[d,good],colors[JR,good],masks[JR][good]]
            assert np.all(dst >= 0)
            local = np.zeros((4,16,96),dtype=bool)
            local[colors[JL,good],masks[JL][good],dst] = True
            rows = np.any(local[left_b] & compatible[:,:,None],axis=1)
            M = np.zeros((96,96),dtype=bool)
            for ix in perms:
                M[ix] |= rows
            yield (n,d,tid,marks), M

def key(M):
    return np.packbits(M,axis=1,bitorder='little').tobytes()

unique = {}
catalog = []
mats = []
for n,d in [(6,1),(7,1),(7,2)]:
    for label,M in sectors(n,d):
        h = key(M)
        if h not in unique:
            unique[h] = len(mats)
            mats.append(M)
        catalog.append((*label,unique[h]))
print("labeled sectors",len(catalog),"distinct exact matrices",len(mats))

# Boolean products: all dot products have at most 96 summands.
def mul(A,B):
    return ((A.astype(np.uint8) @ B.astype(np.uint8)) != 0)

ranks = []
for M in mats:
    P = mul(M,M)
    v = []
    for k in range(3,7):
        P = mul(P,M)
        v.append(int(np.trace(P)))
    ranks.append(v)
for n,d in [(6,1),(7,1),(7,2)]:
    for optional in [False,True]:
        sub = [x for x in catalog if x[:2]==(n,d) and (optional or x[3]==0)]
        vals = [ranks[x[4]] for x in sub]
        worst = min(sub,key=lambda x:ranks[x[4]][0])
        print((n,d),"optional marks" if optional else "unmarked",len(sub),
              "uniform k=3..6 min",np.min(vals,axis=0).tolist(),
              "max",np.max(vals,axis=0).tolist(),
              "worst k=3 (triangulation,mark mask)",worst[2:4])

# For arbitrary mixed words, merge all already-satisfied incoming masks into
# one top state, and allow weakening the outgoing guarantee. These changes
# preserve existence of a closed walk, not its diagonal-state count.
pick = [i for i,(_,_,s) in enumerate(states) if s==15 or s.bit_count()<=2]
small = [states[i] for i in pick]
assert len(small)==60
post = np.array([[a==A and b==B and (s.bit_count()>=3 or (s&t)==t)
                  for A,B,t in small] for a,b,s in states])
norm = [mul(M[pick],post) for M in mats]

# Entrywise-minimal generators suffice for universal positivity: replacing
# a letter by a smaller relation can only remove closed walks.
def minimize(ids):
    candidates = {}
    for i in ids:
        x = int.from_bytes(key(norm[i]),'little')
        candidates.setdefault(x,i)
    keep = []
    for x,i in sorted(candidates.items(),key=lambda z:z[0].bit_count()):
        if not any((y & x)==y for y,_ in keep):
            keep.append((x,i))
    return [i for _,i in keep]

def traces(A, count=8):
    P = A
    out = []
    for k in range(1,count+1):
        out.append(int(np.trace(P)))
        P = mul(P,A)
    return out

for name,ids in [
    ('all unmarked',[x[4] for x in catalog if x[3]==0]),
    ('unmarked single-edge + optionally marked two-edge',
     [x[4] for x in catalog if x[1]==2 or x[3]==0]),
    ('all optionally marked',range(len(mats)))]:
    keep = minimize(ids)
    H = np.logical_and.reduce([norm[i] for i in keep])
    print(name,"minimal generators",len(keep),"common entries",int(H.sum()),
          "common-relation traces 1..8",traces(H),flush=True)
    if len(keep) <= 180:
        H2 = np.ones_like(H)
        for i in keep:
            for j in keep:
                H2 &= mul(norm[i],norm[j])
            if not H2.any():
                break
        print("  common two-letter entries",int(H2.sum()),
              "traces 1..8",traces(H2),
              "common three-letter lower bound traces",traces(mul(H2,H)),flush=True)

with tempfile.NamedTemporaryFile(prefix='collar_',suffix='.npz',delete=False) as f:
    np.savez_compressed(f, catalog=np.array(catalog), mats=np.stack(mats),
                        norm=np.stack(norm), ranks=np.array(ranks))
    print("matrix cache",f.name)
```
