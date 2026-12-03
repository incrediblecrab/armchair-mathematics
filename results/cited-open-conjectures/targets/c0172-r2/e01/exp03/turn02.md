```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# Each end row is a path 0-1-2-3. Left cap: close it by 30, add
# diagonal 02, and stellar-subdivide both triangles. Right cap:
# add a fan apex adjacent to 0,1,2,3 and subdivide its three triangles.
# The subdivisions force rainbow faces; using each missing color on
# its guard satisfies every corner. Enumerate the cap patterns directly.
B = np.array(list(product(range(4), repeat=4)), dtype=int)
def norm(b):
    d = dict.fromkeys(b)
    d.update(zip(d, range(len(d))))
    return tuple(d[x] for x in b)
P = sorted({norm(b) for b in B})
A = np.array(P)
pid = np.array([P.index(norm(b)) for b in B])
L = [i for i,(a,b,c,d) in enumerate(P)
     if len({a,b,c}) == len({a,c,d}) == 3]
R = [i for i,p in enumerate(P)
     if any(all(len({h,x,y}) == 3 for x,y in zip(p,p[1:]))
            for h in range(4))]
print("left, right cap patterns:", [P[i] for i in L], [P[i] for i in R],
      flush=True)
assert len(L) == 2 and len(R) == 4

# Relabel the processed masks by the same permutation as their new row.
rename = np.zeros((256,16), dtype=int)
for k,b in enumerate(B):
    order = list(dict.fromkeys(b))
    order += sorted(set(range(4))-set(order))
    for m in range(16):
        rename[k,m] = sum(((m >> c) & 1) << j for j,c in enumerate(order))
sat = np.array([15 if m.bit_count() >= 3 else m for m in range(16)])
intr = np.array([[1<<b[1], (1<<b[0])|(1<<b[2]), (1<<b[1])|(1<<b[3]),
                  1<<b[2]] for b in B])
sh = np.arange(4)*4
capids = (np.array(L)<<16) | 65535
hist = {r: Counter() for r in (2,3,4,8,32)}
cycles = Counter()
worst = (9,None)
bad = []
skipped = tested = 0

for positions in combinations(range(6),3):
    w = ''.join('L' if t in positions else 'R' for t in range(6))
    i = j = 0
    cross = [(0,0)]
    faces = []
    rainbow = np.zeros((len(P),256),dtype=int)
    for t,c in enumerate(w):
        if c == 'L':
            faces.append(((i,i+1),(j,)))
            x,y,z = A[:,i,None], A[:,i+1,None], B[None,:,j]
            i += 1
        else:
            faces.append(((i,),(j,j+1)))
            x,y,z = A[:,i,None], B[None,:,j], B[None,:,j+1]
            j += 1
        rainbow |= ((x!=y)&(x!=z)&(y!=z)).astype(int)<<t
        cross.append((i,j))
    old = np.zeros((256,4),dtype=int)
    new = np.zeros((len(P),4),dtype=int)
    for i,j in cross:
        old[:,i] |= 1<<B[:,j]
        new[:,j] |= 1<<A[:,i]
    for g in range(64):
        covered = [set(),set()]
        for t,face in enumerate(faces):
            if (g>>t)&1:
                for s in (0,1):
                    covered[s].update(face[s])
        if len(covered[0]|covered[1]) == 4:
            skipped += 1
            continue
        tested += 1
        allowed = (rainbow & g) == g
        incoming = sat[new[:,None,:] | intr[None,:,:]]
        incoming[:,:,list(covered[1])] = 15
        enc = np.sum(rename[np.arange(256)[None,:,None],incoming] << sh, axis=2)
        enc |= pid[None,:]<<16
        ids = np.unique(np.concatenate((enc[allowed],capids)))
        ix = np.searchsorted(ids,enc)
        ms = (ids[:,None]>>sh)&15
        classes = ids>>16
        contribution = old.copy()
        contribution[:,list(covered[0])] = 15
        groups = []
        for a in range(len(P)):
            u = np.flatnonzero(classes==a)
            b = np.flatnonzero(allowed[a])
            if not len(u) or not len(b):
                continue
            can = (sat[ms[u,None,:] | contribution[None,b,:]] == 15).all(axis=2)
            groups.append((u,ix[a,b],can))
        v = np.zeros(len(ids),dtype=np.uint8)
        v[np.searchsorted(ids,capids)] = 1 << np.arange(len(L))
        seen = {}
        relations = []
        while v.tobytes() not in seen:
            seen[v.tobytes()] = len(relations)
            rel = sum(int(np.bitwise_or.reduce(v[classes==a],initial=0)) << (2*j)
                      for j,a in enumerate(R))
            relations.append(rel)
            nxt = np.zeros_like(v)
            for u,targets,can in groups:
                bits = np.bitwise_or.reduce(np.where(can,v[u,None],0),axis=0)
                np.bitwise_or.at(nxt,targets,bits)
            v = nxt
        start = seen[v.tobytes()]
        period = len(relations)-start
        cycles[start,period] += 1
        def at(r):
            return relations[r if r < len(relations) else start+(r-start)%period]
        for r,h in hist.items():
            h[at(r)] += 1
        for r in range(2,max(2,start)+period):
            q = at(r)
            if q.bit_count() < worst[0]:
                worst = (q.bit_count(),(w,g,r,q))
            if not q:
                bad.append((w,g,r))
print("homogeneous slices tested, skipped (full corner coverage):",tested,skipped)
print("bit (2*j+i) means left pattern i reaches right pattern j, in printed order")
for r,h in hist.items():
    print("r =",r,"relation mask: frequency",sorted(h.items()))
print("full transfer vector (cycle start, period): frequency",sorted(cycles.items()))
print("minimum surviving pattern pairs and first attaining input:",worst)
print("zero relations at any repetition r>=2:",len(bad),bad[:10])
```
