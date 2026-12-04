```python
import itertools as it
from collections import Counter
import numpy as np

# Canonicalize subsets of F_2^5 by splitting on all 31 hyperplane
# directions, trying both orders of the halves. Within a fixed split,
# the halves have independent translations and a common GL(4,2) action.
cols = np.array([
    (a,b,c,d)
    for a in range(1,16) for b in range(1,16) if b != a
    for c in range(1,16) if c not in (a,b,a^b)
    for d in range(1,16) if d not in (a,b,c,a^b,a^c,b^c,a^b^c)
], dtype=np.uint8)
assert len(cols) == 20160
images = np.zeros((len(cols),16), dtype=np.uint8)
for x in range(1,16):
    t = x & -x
    images[:,x] = images[:,x^t] ^ cols[:,t.bit_length()-1]
def encode(a):
    return a.astype(np.int32) @ np.array([1,16,256,4096], dtype=np.int32)
idx = np.full(65536,-1,dtype=np.int32)
idx[encode(cols)] = np.arange(len(cols))
inv = idx[encode(np.argsort(images,axis=1)[:,[1,2,4,8]])]
assert np.min(inv) >= 0
L = np.zeros((4,16,len(cols)),dtype=np.uint16)
single = np.left_shift(np.uint16(1),images.astype(np.uint16))
for k in range(4):
    for j in range(1,16):
        t = j & -j
        L[k,j] = L[k,j^t] | single[:,4*k+t.bit_length()-1]
def act(x,i):
    return L[0,x&15,i] | L[1,(x>>4)&15,i] | L[2,(x>>8)&15,i] | L[3,(x>>12)&15,i]

raw = np.arange(65536,dtype=np.uint32)
norm = raw.astype(np.uint16)
for step,low in [(1,0x5555),(2,0x3333),(4,0x0f0f),(8,0x00ff)]:
    perm = ((raw&low)<<step) | ((raw>>step)&low)
    norm = np.minimum(norm,norm[perm])
trans_reps = list(map(int,np.unique(norm)))
cid = np.full(65536,-1,dtype=np.int32)
align = np.full(65536,-1,dtype=np.int32)
relative = []
for q in trans_reps:
    if cid[q] >= 0:
        continue
    orbit = norm[act(q,slice(None))]
    cid[orbit] = len(relative)
    align[orbit] = inv
    stab = np.flatnonzero(orbit == q)
    row = np.full(65536,-1,dtype=np.int32)
    for v in trans_reps:
        if row[v] < 0:
            row[norm[act(v,stab)]] = v
    relative.append(row)
relative = np.array(relative)

bits = np.zeros((32,2,31),dtype=np.uint16)
for f in range(1,32):
    j = (f & -f).bit_length()-1
    for x in range(32):
        p = (x & ((1<<j)-1)) | ((x>>(j+1))<<j)
        bits[x,(x&f).bit_count()%2,f-1] = 1<<p
tab = np.zeros((4,256,2,31),dtype=np.uint16)
for k in range(4):
    for b in range(1,256):
        t = b & -b
        tab[k,b] = tab[k,b^t] | bits[8*k+t.bit_length()-1]
def canonical(masks):
    u = np.asarray(masks,dtype=np.uint32)
    halves = tab[0,u&255] | tab[1,(u>>8)&255] | tab[2,(u>>16)&255] | tab[3,u>>24]
    a = norm[halves]
    i = align[a]
    b = norm[act(halves[:,::-1,:],i)]
    labels = (cid[a]<<16) + relative[cid[a],b]
    return np.min(labels,axis=(1,2))

levels = [[0]]
for size in range(1,16):
    candidates = sorted({s | (1<<j) for s in levels[-1] for j in range(32) if not (s>>j)&1})
    keys = canonical(candidates)
    _, keep = np.unique(keys,return_index=True)
    levels.append(sorted(candidates[i] for i in keep))
print("affine orbit counts at sizes 0..15:", list(map(len,levels)), flush=True)

planes = sorted({tuple(sorted((a,b,a^b))) for a,b in it.combinations(range(1,32),2)})
assert len(planes) == 155
def marks(s):
    sites = [x for x in range(32) if (s>>x)&1]
    pairs = [sum((s>>(x^d))&1 for x in sites)//2 for d in range(32)]
    good = 0
    for w,x,y,z in it.combinations(sites,4):
        d = w^x^y^z
        if d == 0 or good>>d&1 or pairs[d] < 5:
            continue
        # No two of these four distinct sites differ by their four-way XOR.
        lost = sum((s>>(v^d))&1 for v in (w,x,y,z))
        if pairs[d]-lost >= 5:
            good |= 1<<d
    return good

for m in (2,3,4):
    n = 23-2*m
    reps = levels[n] if n <= 16 else sorted(0xffffffff ^ s for s in levels[32-n])
    rows = []
    for s in reps:
        g = marks(s)
        missed = sum(all(not (g>>x)&1 for x in p) for p in planes)
        rows.append((s,g,missed))
    print("m =",m,"reps =",len(reps),"missed (rep,plane) =",sum(r[2] for r in rows),
          "miss histogram =",sorted(Counter(r[2] for r in rows).items()))
    print("only survivors (residual site mask, marked direction mask, missed planes):",
          [r for r in rows if r[2]], flush=True)
```
