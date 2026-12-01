```python
import math
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

FULL = (1 << 32) - 2  # bit p represents the nonzero column p
ORDER = math.prod(32 - (1 << i) for i in range(5))

def byte_tables(perms):
    g, n = perms.shape
    dtype = np.uint16 if n == 16 else np.uint32
    bits = np.array(1, dtype=dtype) << perms.astype(dtype)
    tabs = []
    for j in range(0, n, 8):
        tab = np.zeros((g, 256), dtype=dtype)
        for i in range(8):
            k = 1 << i
            tab[:, k:2*k] = tab[:, :k] | bits[:, j+i, None]
        tabs.append(tab)
    return tabs

# Canonicalize a colored point set with one distinguished hyperplane.
# In adapted coordinates it is (A,B), with A linear and B affine.
bases = [(a,b,c,d) for a in range(1,16) for b in range(1,16) if b != a
         for c in range(1,16) if c not in (a,b,a^b)
         for d in range(1,16) if d not in (a,b,a^b,c,c^a,c^b,c^a^b)]
assert len(bases) == 20160
bas = np.asarray(bases, dtype=np.uint8)
P = np.zeros((len(bas),16), dtype=np.uint8)
for x in range(1,16):
    e = x & -x
    P[:,x] = P[:,x^e] ^ bas[:,e.bit_length()-1]
L, U = byte_tables(P)
baseidx = {b:i for i,b in enumerate(bases)}
inv = np.array([baseidx[tuple(row)] for row in np.argsort(P,axis=1)[:,[1,2,4,8]]])
aclass = np.full(65536,-1,dtype=np.int16)
move = np.zeros(65536,dtype=np.int32)
areps, stabs = [], []
for a in range(0,65536,2):
    if aclass[a] != -1:
        continue
    img = L[:,a&255] | U[:,a>>8]
    aclass[img] = len(areps)
    move[img] = inv
    areps.append(a)
    stabs.append(np.flatnonzero(img == a))
areps = np.array(areps,dtype=np.uint32)

tr = np.arange(16,dtype=np.uint8)
tl,tu = byte_tables(tr[:,None] ^ tr[None,:])
m16 = np.arange(65536,dtype=np.uint32)
images = tl[:,m16&255] | tu[:,m16>>8]
tcanon = images.min(axis=0)
tfix = (images == m16).sum(axis=0)
treps = np.flatnonzero(tcanon == m16).tolist()
del images
bcanon = np.full((len(areps),65536),-1,dtype=np.int32)
pair_stab = {}
for i,stab in enumerate(stabs):
    row = bcanon[i]
    for b in treps:
        if row[b] != -1:
            continue
        orb = np.unique(tcanon[L[stab,b&255] | U[stab,b>>8]])
        row[orb] = b
        orbit_size = len(orb) * (16 // int(tfix[b]))
        group_size = 16 * len(stab)
        assert group_size % orbit_size == 0
        pair_stab[int(areps[i]) | (b<<16)] = group_size // orbit_size

# Forget the distinguished hyperplane by minimizing over its 31 choices.
coords = []
for v in range(1,32):
    pivot = (v & -v).bit_length()-1
    coords.append([((x & ((1<<pivot)-1)) | ((x>>(pivot+1))<<pivot)
                    | (((x&v).bit_count()%2)<<4)) for x in range(32)])
ht = byte_tables(np.array(coords,dtype=np.uint8))
def canon(es):
    es = np.asarray(es,dtype=np.uint32)
    klist, nlist = [], []
    for off in range(0,len(es),1024):
        e = es[off:off+1024]
        z = ht[0][:,e&255] | ht[1][:,(e>>8)&255] | ht[2][:,(e>>16)&255] | ht[3][:,e>>24]
        a, b = z&65535, z>>16
        i, g = aclass[a], move[a]
        assert i.min() >= 0
        bb = tcanon[L[g,b&255] | U[g,b>>8]]
        bc = bcanon[i,bb]
        assert bc.min() >= 0
        pair = areps[i] | (bc.astype(np.uint32)<<16)
        k = pair.min(axis=0)
        klist.append(k)
        nlist.append((pair == k).sum(axis=0))
    return np.concatenate(klist), np.concatenate(nlist)

levels = [[0]]
weights = {0:1}
for n in range(1,16):
    ex, parent = [], []
    for e in levels[-1]:
        avail = FULL ^ e
        while avail:
            p = avail & -avail
            avail ^= p
            ex.append(e|p)
            parent.append(e)
    keys, _ = canon(ex)
    allkeys, ki = np.unique(keys,return_inverse=True)
    # Canonical parent orbit: delete the least point of the canonical image.
    cp, _ = canon(allkeys & (allkeys-np.uint32(1)))
    accepted = np.unique(keys[np.asarray(parent,dtype=np.uint32) == cp[ki]])
    assert np.array_equal(accepted,allkeys)
    ck, multiplicity = canon(accepted)
    assert np.array_equal(ck,accepted)
    reps = accepted.tolist()
    for e,h in zip(reps,multiplicity.tolist()):
        aut = pair_stab[e]*h
        assert ORDER % aut == 0
        weights[e] = ORDER//aut
    assert sum(weights[e] for e in reps) == math.comb(31,n)
    levels.append(reps)
print("All-subset orbits by size 0..15:", [len(r) for r in levels], flush=True)

for n in range(16,32):
    reps = [FULL^e for e in levels[31-n]]
    levels.append(reps)
    for e in reps:
        weights[e] = weights[FULL^e]
assert all(sum(weights[e] for e in r) == math.comb(31,n) for n,r in enumerate(levels))
E = np.array(sum(levels,[]),dtype=np.uint32)

# Ambient subspaces, represented by masks excluding zero.
spaces = [[0]]
for r in range(1,6):
    nxt = set()
    for w in spaces[-1]:
        old = [p for p in range(1,32) if w>>p&1]
        for x in range(1,32):
            if not (w>>x&1):
                nxt.add(w | (1<<x) | sum(1<<(p^x) for p in old))
    spaces.append(sorted(nxt))
assert list(map(len,spaces)) == [1,31,155,155,31,1]
valid = {}
for r in range(1,6):
    rows = []
    for w in spaces[r]:
        cuts = np.array([w^u for u in spaces[r-1] if u&w == u],dtype=np.uint32)
        rows.append(np.all((cuts[:,None] & E) != 0,axis=0))
    valid[r] = np.array(rows)
spanning = valid[5][0]
E = E[spanning]
for r in range(1,5):
    valid[r] = valid[r][:,spanning]
ns = np.array([int(e).bit_count() for e in E])
labeled = [sum(weights[int(e)] for e in E[ns==n]) for n in range(32)]
for n in range(32):
    exact = sum(len(spaces[r]) * (-1)**(5-r) * (1<<math.comb(5-r,2))
                * math.comb((1<<r)-1,n) for r in range(6))
    assert exact == labeled[n]
print("Spanning orbits 5..31:", np.bincount(ns,minlength=32)[5:].tolist(),
      "total",len(E),"labeled",sum(labeled), flush=True)

# Flag-f counts by upper endpoint. Subset Moebius inversion gives flag-h.
inc = {(s,r):csr_matrix(np.array([[int(u&w == u) for u in spaces[s]] for w in spaces[r]],
                                 dtype=np.int64))
       for r in range(2,5) for s in range(1,r)}
f = np.ones((16,len(E)),dtype=np.int64)
dp = {}
for m in range(1,16):
    r = m.bit_length()
    sub = m ^ (1<<(r-1))
    v = valid[r].astype(np.int64)
    if sub:
        v *= inc[sub.bit_length(),r] @ dp[sub]
    dp[m] = v
    f[m] = v.sum(axis=0)
h = f.copy()
for i in range(4):
    for m in range(16):
        if m & (1<<i):
            h[m] -= h[m^(1<<i)]
a,b,c = h[15], h[14]+h[13]+h[11], h[10]
assert np.all((a>0)&(b>0)&(c>0))
assert tuple(int(z[ns==5][0]) for z in (a,b,c)) == (1,22,16)
assert tuple(int(z[ns==31][0]) for z in (a,b,c)) == (1024,3872,900)

def detail(i):
    e = int(E[i])
    aa,bb,cc = (int(z[i]) for z in (a,b,c))
    return dict(columns=[p for p in range(1,32) if e>>p&1], orbit=weights[e],
                gamma=(aa,bb,cc), H=(aa,4*aa+bb,6*aa+2*bb+cc,4*aa+bb,aa),
                D=bb*bb-4*aa*cc, ratio=str(Fraction(bb*bb,4*aa*cc)))
D = b*b-4*a*c
ratios = [Fraction(int(bb)**2,4*int(aa)*int(cc)) for aa,bb,cc in zip(a,b,c)]
ratio = min(ratios)
print("D: negative,zero,minimum,maximum:",int(sum(D<0)),int(sum(D==0)),int(D.min()),int(D.max()))
if np.any(D<0):
    print("COUNTEREXAMPLE:",detail(int(np.argmin(D))))
print("Min D:",detail(int(np.argmin(D))))
print("Min ratio:",ratio,"attainments",ratios.count(ratio),detail(ratios.index(ratio)))
for k in (4,3,2,1):
    q = k*k*a-k*b+c
    print("k, range of k^2 G(-1/k), orbit counts (-,0,+):",
          k,(int(q.min()),int(q.max())),(int(sum(q<0)),int(sum(q==0)),int(sum(q>0))))
    if k==4:
        print("Sizes at which G(-1/4)>=0:", sorted(set(map(int,ns[q>=0]))))
```

