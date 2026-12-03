```python
import time
from itertools import permutations
from collections import Counter
import numpy as np

start = time.monotonic()
with np.load('/tmp/collar_k8c8f5le.npz') as z:
    cat, exact, norm = z['catalog'], z['mats'], z['norm']

states = [(a,b,s) for a in range(3) for b in range(4) for s in range(16)
          if s & (1<<a) and (s==15 or s.bit_count()<=2)]
assert len(states)==60
index = {x:i for i,x in enumerate(states)}
per = []
for pi in permutations(range(3)):
    p = pi + (3,)
    pm = [sum(1<<p[c] for c in range(4) if s & (1<<c)) for s in range(16)]
    per.append([index[p[a],p[b],pm[s]] for a,b,s in states])
orbits = sorted({tuple(sorted({q[i] for q in per})) for i in range(60)})
rep = np.array([orb[0] for orb in orbits])
for q in per:
    assert np.array_equal(norm[:,q][:,:,q],norm)
print("state orbits",len(rep),flush=True)

# Pack each representative row in exactly eight bytes, so inclusion is one
# integer subset comparison and Boolean products can use byte lookup tables.
weights = np.uint64(1) << np.arange(60,dtype=np.uint64)
rows = norm.astype(np.uint64) @ weights
def ky(r):
    return int.from_bytes(r.astype('<u8',copy=False).tobytes(),'little')
def unpack(k):
    return np.frombuffer(k.to_bytes(8*len(rep),'little'),dtype='<u8')
def dominates(smaller,larger):
    return smaller & larger == smaller

def reduced(items):
    found = {}
    for k in sorted(items,key=int.bit_count):
        if not any(dominates(h,k) for h in found):
            found[k] = items[k]
    return found

pool = {}
for i in range(len(rows)):
    pool.setdefault(ky(rows[i,rep]),(i,))
gens = [w[0] for w in reduced(pool).values()]
lab = {}
for n,d,t,m,i in cat.tolist():
    lab.setdefault(i,(n,d,t,m))
print("minimal normalized generator IDs",gens,flush=True)

lut = {}
for g in gens:
    table = np.zeros((8,256),dtype=np.uint64)
    for j in range(8):
        for v in range(1,256):
            bit = v & -v
            i = 8*j + bit.bit_length()-1
            table[j,v] = table[j,v-bit] | (rows[g,i] if i<60 else np.uint64(0))
    lut[g] = table

def successors(parents):
    keys = list(parents)
    data = np.stack([unpack(k) for k in keys])
    chunks = [((data>>(8*j))&255).astype(np.uint8) for j in range(8)]
    out = {}
    for g in gens:
        tab = lut[g]
        dest = tab[0,chunks[0]]
        for j in range(1,8):
            dest |= tab[j,chunks[j]]
        for k,r in zip(keys,dest):
            out.setdefault(ky(r),parents[k]+(g,))
    return out

diag = [1<<(64*h+int(i)) for h,i in enumerate(rep)]
def trace(k):
    return sum(len(orb) for orb,u in zip(orbits,diag) if k&u)

def rawtr(w):
    A = exact[w[0]].astype(np.uint8)
    for g in w[1:]:
        A = (A @ exact[g].astype(np.uint8) != 0).astype(np.uint8)
    return int(A.trace())

def showmin(D):
    k = min(D,key=trace)
    w = D[k]
    print("minimum normalized returning states",trace(k),
          "same word exact 96-state trace",rawtr(w),
          "labels",[lab[g] for g in w],flush=True)

frontier = {ky(rows[g,rep]):(g,) for g in gens}
for length in [2,3]:
    children = successors(frontier)
    frontier = reduced(children)
    print("length",length,"distinct products from preceding minima",len(children),
          "minimal",len(frontier),flush=True)
    showmin(frontier)

# An invariant suffices for ALL lengths: every length-three product contains
# some base relation, and right-multiplication never leaves their upward closure.
# Keep word witnesses so a zero normalized trace can be checked in exact states.
basis = dict(frontier)
for length in range(4,31):
    if any(trace(k)==0 for k in frontier):
        print("ZERO in valid length",flush=True)
        break
    children = successors(frontier)
    print("extension to",length,"distinct children",len(children),flush=True)
    if any(trace(k)==0 for k in children):
        showmin(children)
        print("ZERO in valid length",flush=True)
        break
    merged = dict(basis)
    for k,w in children.items():
        merged.setdefault(k,w)
    newbasis = reduced(merged)
    frontier = {k:w for k,w in newbasis.items() if k not in basis}
    basis = newbasis
    print("basis",len(basis),"new minima",len(frontier),
          "basis trace range",(min(map(trace,basis)),max(map(trace,basis))),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not frontier:
        print("INDUCTIVE CLOSURE: every mixed cyclic word of length >=3 has positive exact trace")
        print("minimal witness-length histogram",sorted(Counter(map(len,basis.values())).items()))
        showmin(basis)
        break
    if time.monotonic()-start>210:
        print("time budget; no closure claimed")
        break
```
