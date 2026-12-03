```python
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
from time import monotonic
import pickle
import numpy as np

base = Path("/tmp/triangle-mask-gkk3o8m6/bare.pkl")
with base.open("rb") as f:
    sigs, full, pieces, bare = pickle.load(f)

def minima(masks):
    out = []
    for m in sorted(set(masks), key=lambda x: (x.bit_count(), x)):
        if not any((m & v) == v for v in out):
            out.append(m)
    return tuple(sorted(out))

def face_types(g, d):
    return tuple(9*d[i] + 3*d[j] + d[k] for i,j,k in g["FE"])

# Witnesses use the exact ordered child keys. Keep earlier witnesses immutable
# so that even a dominated mask referenced by a later disk can be rebuilt.
witness = {(t,m): (0,b"",()) for t,m in full.items()}
for n in (4,6):
    for (t,m), d in bare[n][1].items():
        ts = face_types(pieces[n], d)
        assert t == ts[0]
        witness.setdefault((t,m), (n,d,tuple((u,full[u]) for u in ts[1:])))
A = {t:minima([full[t], *bare[4][0][t], *bare[6][0][t]]) for t in full}

def size(g, A):
    lens = np.array([len(A.get(t,())) for t in range(27)], dtype=np.int64)
    return int(lens[g["ft"][:,1:]].prod(axis=1).sum())

def compose(n, A):
    g = pieces[n]
    e, faces = g["eb"], g["fb"]
    parent = {t:[(1<<h,b) for h,b in enumerate(faces[0]) if m>>h & 1]
              for t,m in full.items()}
    allow = [{t:tuple((m, sum(b for h,b in enumerate(face) if m>>h & 1))
                      for m in masks) for t,masks in A.items()} for face in faces[1:]]
    counts = {t:Counter() for t in full}
    for row, face_row in zip(g["D"], g["ft"]):
        d, ts = row.tobytes(), face_row.tobytes()
        t = ts[0]
        colors = e[0][d[0]]
        for j in range(1,len(d)):
            colors &= e[j][d[j]]
        variable = []
        for j,u in enumerate(ts[1:]):
            options = allow[j][u]
            if len(options) > 1:
                variable.append((j,options))
            elif options[0][0] != full[u]:
                colors &= options[0][1]
        for choice in product(*(opts for _,opts in variable)):
            possible = colors
            for _,b in choice:
                possible &= b
            m = sum(bit for bit,b in parent[t] if possible & b)
            counts[t][m] += 1
            if (t,m) not in witness:
                child = [(u,A[u][0]) for u in ts[1:]]
                for (j,_),(v,_) in zip(variable,choice):
                    child[j] = (ts[j+1],v)
                witness[t,m] = (n,d,tuple(child))
    return counts

start = monotonic()
history = []
stable = False
for depth in range(2,20):
    sizes = [size(pieces[n], A) for n in (4,6)]
    print("depth",depth,"labelled compositions to project",sizes,flush=True)
    if sum(sizes) > 4_000_000 or monotonic()-start > 160:
        break
    H = {n:compose(n,A) for n in (4,6)}
    assert sizes == [sum(sum(h.values()) for h in H[n].values()) for n in (4,6)]
    B = {t:minima([*A[t], *H[4][t], *H[6][t]]) for t in A}
    changes = {t:(A[t],B[t]) for t in A if A[t] != B[t]}
    print("distinct projected (metric,mask) by piece",
          [sum(map(len,H[n].values())) for n in (4,6)],
          "minimal masks",sum(map(len,B.values())),"changes",changes,flush=True)
    history.append((depth,sizes,H))
    A = B
    if not changes:
        stable = True
        break
    if any(0 in ms for ms in A.values()):
        break

pairmeet = Counter()
for ms in A.values():
    for m,v in product(ms, repeat=2):
        pairmeet[(m & v).bit_count()] += 1
print("stable",stable,"ordered minimal-mask pairs by intersection size",sorted(pairmeet.items()))
print("signature order",sigs)
for t,ms in A.items():
    print((t//9+1,t//3%3+1,t%3+1), ms)
out = base.with_name("closure.pkl")
with out.open("wb") as f:
    pickle.dump((A,witness,history,stable),f,protocol=5)
print("saved",out,flush=True)
```
