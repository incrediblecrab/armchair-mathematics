```python
import itertools as it
import numpy as np
from functools import lru_cache

mult = (3, 5, 4, 4, 4, 4, 4, 4)
blue = lambda x, y: (x-y) % 8 in (1, 4, 7)
A, B, C = (1, 4, 7), (1, 4, 6), (1, 3, 6)
assert all(sum(mult[x] for x in h) == 13 and
           not any(blue(x,y) for x,y in it.combinations(h,2)) for h in (A,B,C))
print("blue edges", sum(mult[x]*mult[y] for x,y in it.combinations(range(8),2) if blue(x,y)),
      "blue label triangles", sum(all(blue(x,y) for x,y in it.combinations(t,2))
                                  for t in it.combinations(range(8),3)), flush=True)

@lru_cache(None)
def masks(n,k):
    return np.array([sum(1 << i for i in t) for t in it.combinations(range(n),k)], dtype=np.int32)

@lru_cache(None)
def index(n,k):
    out = np.full(1 << n, -1, dtype=np.int32)
    out[masks(n,k)] = np.arange(len(masks(n,k)))
    return out

def pack(x):
    return int.from_bytes(np.packbits(x, axis=None, bitorder='little').tobytes(), 'little')

# A 13-clique has s marked members, exactly those blue to the inserted
# label. Rows are marked-position masks; columns place k identical copies.
@lru_cache(None)
def legal(s,k):
    n = 13+k
    m, ins = masks(13,s), masks(n,k)
    copies = ((ins[:,None] >> np.arange(n)) & 1).astype(bool)
    old = np.maximum(0, np.cumsum(~copies,axis=1)-1)
    shape = (len(m),len(ins))
    bits = np.prod(shape).item()
    universe = (1 << bits)-1
    X, D = [], []
    for p in range(n):
        X.append(pack(np.broadcast_to(copies[:,p], shape)))
        D.append(pack((((m[:,None] >> old[None,:,p]) & 1) != 0) & ~copies[None,:,p]))
    red = {(i,j):universe ^ ((X[i]&D[j]) | (D[i]&X[j]))
           for i,j in it.combinations(range(n),2)}
    path = [z for i in range(7) for z in (i,13-i)]
    valid = universe
    for t in it.combinations(range(n),14):
        for direction in (t,t[::-1]):
            hit = valid
            for u,v in zip(path,path[1:]):
                i,j = direction[u],direction[v]
                hit &= red[min(i,j),max(i,j)]
                if not hit:
                    break
            valid ^= hit
    data = np.frombuffer(valid.to_bytes((bits+7)//8,'little'),dtype=np.uint8)
    out = np.unpackbits(data,bitorder='little',count=bits).reshape(shape).astype(bool)
    print("projection s,k =",s,k,"legal extensions",int(out.sum()),
          "extendible marked orders",int(out.any(axis=1).sum()),"/",len(m),flush=True)
    return out

# Generic core coordinates: first label (1) occurs five times, the
# other two each four. No reversal or run restriction.
rows = [(int(f),int(g),8191 ^ int(f) ^ int(g)) for f in masks(13,5)
        for g in masks(13,4) if not (int(f)&int(g))]
words = np.array(rows,dtype=np.int32)
viable = {}
for h in (A,B,C):
    live = np.ones(len(words),dtype=bool)
    for k_mode in ("single","all"):
        for x in sorted(set(range(8))-set(h)):
            cols = [i for i,y in enumerate(h) if blue(x,y)]
            s = sum(mult[h[i]] for i in cols)
            if s == 13:
                continue
            d = np.bitwise_or.reduce(words[:,cols],axis=1) if cols else np.zeros(len(words),dtype=np.int32)
            allowed = legal(s,1 if k_mode=="single" else mult[x]).any(axis=1)
            live &= allowed[index(13,s)[d]]
        print("core",h,k_mode,"separately extendible",int(live.sum()),"/",len(live),flush=True)
    viable[h] = live

# T[d,e] joins two complete 13-cliques sharing nine vertices. Replace
# four marked positions d by four new positions e. Retain the pair iff
# at least one actual 17-letter interleaving avoids both red orientations.
allowed = legal(4,4)
four = masks(13,4)
ins = np.array(list(it.combinations(range(17),4)),dtype=np.int32)
gaps = ins - np.arange(4)
T = np.zeros((len(four),len(four)),dtype=np.int32)
for i,d in enumerate(four.tolist()):
    removed_before = np.array([(d & ((1<<g)-1)).bit_count() for g in range(14)])
    e = np.sum(1 << (ins-removed_before[gaps]),axis=1)
    T[i,index(13,4)[e[allowed[i]]]] = 1
assert np.array_equal(T,T.T)
print("distinct compatible four-position-mask pairs",int(T.sum()),flush=True)

# Signature for a core with coordinate j removed: the order of the
# remaining nine, encoded by their five 1's, and the deleted four-mask.
def signature(j):
    f,d = words[:,0],words[:,j]
    f9 = np.zeros(len(words),dtype=np.int32)
    skipped = np.zeros(len(words),dtype=np.int32)
    for p in range(13):
        f9 |= ((f>>p)&1) << np.maximum(p-skipped,0)
        skipped += (d>>p)&1
    return index(9,5)[f9],index(13,4)[d]

sig = {j:signature(j) for j in (1,2)}
def neighbors(live,j):
    t,d = sig[j]
    table = np.zeros((126,715),dtype=np.int32)
    table[t,d] = live
    return (table @ T)[t,d]

# A -- B replaces 7 by 6; B -- C replaces 4 by 3. A pair
# of 17-letter witnesses with the SAME B order always has a common
# interleaving: merge the two lists of insertions gap by gap.
na = neighbors(viable[A],2)
nc = neighbors(viable[C],1)
central = viable[B] & (na>0) & (nc>0)
roots = viable[A] & (neighbors(central,2)>0)
tips = viable[C] & (neighbors(central,1)>0)
print("joint triples of distinct clique orders",
      int((na.astype(np.int64)*nc*viable[B]).sum()),flush=True)
print("orders in such triples: A,B,C",*(int(v.sum()) for v in (roots,central,tips)),flush=True)
print("A-B pairs before C",int(na[viable[B]].sum()),
      "A-B pairs admitting C",int(na[central].sum()),flush=True)
if roots.any():
    i = int(np.flatnonzero(roots)[0])
    print("first jointly supported A",''.join(str(next(A[j] for j in range(3)
          if (int(words[i,j])>>p)&1)) for p in range(13)))
```
