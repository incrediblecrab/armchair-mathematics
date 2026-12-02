```python
from collections import Counter
from hashlib import sha256
from math import comb
import numpy as np

# Independent replay: enumerate noncrossing nine-chord sets directly.
# Use every labelled seed, without identifying rotations or reflections.
n = 12
edges = [(a,b) for a in range(n) for b in range(a+1,n) if 1 < b-a < n-1]
index = {e:i for i,e in enumerate(edges)}
compat = [sum(1 << j for j,(c,d) in enumerate(edges)
              if i != j and not (a<c<b<d or c<a<d<b))
          for i,(a,b) in enumerate(edges)]

def extend(t, available, need):
    if need == 0:
        yield t
        return
    while available.bit_count() >= need:
        b = available & -available
        available ^= b
        yield from extend(t|b, available & compat[b.bit_length()-1], need-1)

T = sorted(extend(0,(1<<len(edges))-1,n-3))
assert len(T) == len(set(T)) == comb(20,10)//11 == 16796
R = [1 << index[tuple(sorted(((a+1)%n,(b+1)%n)))] for a,b in edges]
def rotate(t):
    x = 0
    while t:
        b = t & -t
        x |= R[b.bit_length()-1]
        t ^= b
    return x

groups, seen = [], set()
for t in T:
    if t not in seen:
        orbit, x = [], t
        while x not in seen:
            orbit.append(x)
            seen.add(x)
            x = rotate(x)
        assert x == t
        groups.append(sorted(orbit))  # deliberately NOT rotation-offset order
assert seen == set(T)
m = len(groups)
G = np.zeros((m,16),dtype=np.uint64)
for j,g in enumerate(groups):
    G[j,:len(g)] = g
J = np.arange(m)
U = np.arange(4096,dtype=np.uint16)
pc = np.array([x.bit_count() for x in range(4096)],dtype=np.uint8)
full = np.array([(1<<len(g))-1 for g in groups],dtype=np.uint16)

def meet(t):
    mat = (G & np.uint64(t)) != 0
    return np.packbits(mat,axis=1,bitorder="little").view("<u2").ravel()

q = pc[meet(1 << index[0,2])]
assert int(q.sum()) == 4862
threshold = int(q.sum())+1
valid = np.zeros((m,4096),dtype=bool)
valid[:,0] = True
for i in range(12):
    b = 1<<i
    conflict = np.zeros(m,dtype=np.uint16)
    for j,g in enumerate(groups):
        if i < len(g):
            conflict[j] = sum(1<<h for h in range(i) if not g[h]&g[i])
    valid[:,b:2*b] = (valid[:,:b] & (full[:,None] >= b) &
                       ((conflict[:,None] & U[:b]) == 0))

seeds = [U[valid[j] & (pc == int(q[j])+1)] for j in range(m)]
print("labelled seeds by size:",
      dict(sorted(Counter(int(q[j])+1 for j in range(m) for _ in seeds[j]).items())),
      flush=True)
audit = sha256()
roundno = 0
def max_table():
    tab = np.where(valid,pc[None,:],np.uint8(0))
    for k in range(12):
        v = tab.reshape(m,-1,2,1<<k)
        np.maximum(v[:,:,1,:],v[:,:,0,:],out=v[:,:,1,:])
    return tab

while any(len(s) for s in seeds):
    roundno += 1
    B = max_table()   # frozen until every labelled seed in this round is tested
    old = sum(map(len,seeds))
    worst = (-1,)
    live_shapes = 0
    for j,g in enumerate(groups):
        us = seeds[j]
        if not len(us):
            continue
        M = np.stack([meet(t) for t in g])
        picks = np.array([[h for h in range(len(g)) if int(u)>>h&1] for u in us])
        L = M[picks[:,0]].copy()
        for col in picks.T[1:]:
            L &= M[col]
        ub = B[J,L].sum(axis=1,dtype=np.int32)
        h = int(np.argmax(ub))
        if int(ub[h]) > worst[0]:
            chosen = [g[i] for i in picks[h]]
            rotations = [g[0]]
            for _ in range(1,len(g)):
                rotations.append(rotate(rotations[-1]))
            worst = (int(ub[h]),hex(g[0]),[i for i,t in enumerate(rotations) if t in chosen],
                     int(pc[L[h]].sum()))
        fail = ub < threshold
        for u,w in zip(us[fail],ub[fail]):
            audit.update(f"{roundno} {g[0]:x} {int(u):x} {int(w)}\n".encode())
        valid[j,us[fail]] = False
        seeds[j] = us[~fail]
        live_shapes += bool(len(seeds[j]))
    remaining = sum(map(len,seeds))
    print("round",roundno,"unconditioned sum",int(B[J,full].sum()),"tested",old,
          "eliminated",old-remaining,"remaining",remaining,"remaining rotation orbits",
          live_shapes,"largest (bound, base, rotation offsets, |L|)",worst,flush=True)
    if old == remaining:
        break
    for k in range(12):  # forbid every superset of every discarded labelled seed
        v = valid.reshape(m,-1,2,1<<k)
        v[:,:,1,:] &= v[:,:,0,:]

B = max_table()
print("labelled trace SHA256",audit.hexdigest())
print("remaining",sum(map(len,seeds)),"final orbit maxima equal every ear quota",
      np.array_equal(B[J,full],q),"full sum",int(B[J,full].sum()))
assert not any(len(s) for s in seeds) and np.array_equal(B[J,full],q)
```
