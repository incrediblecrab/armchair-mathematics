```python
import itertools as it
import shutil
from collections import Counter
import numpy as np

R = [32767,81919,204799,219135,462847,464895,472063,472959,474975,505719,
     515447,989055,996223,997215,1021815,1023351,1513343,1521503,1522047,
     1523039,1544031,1547639,1566551,1808343,2070359,2074455,18299231,
     25659255,136025943,143099767]
planes = sorted({tuple(sorted((a,b,a^b))) for a,b in it.combinations(range(1,32),2)})

# Put K in coordinates {0,1,2,3}. Canonicalize the residual site set
# under affine transformations preserving this plane of directions.
def coordmap(a,b):
    basis = [0,a,b,a^b]
    for v in (1,2,4,8,16):
        if v not in basis:
            basis += [v^u for u in basis]
    assert len(basis) == 32
    return [basis.index(x) for x in range(32)]
maps = [coordmap(*p[:2]) for p in planes]

raw = np.arange(65536,dtype=np.uint32)
norm = raw.astype(np.uint16)
for k,low in [(1,0x5555),(2,0x3333),(4,0x0f0f),(8,0xff)]:
    norm = np.minimum(norm,norm[((raw&low)<<k)|((raw>>k)&low)])
cols = [(a,b,c,d) for a,b in it.permutations((1,2,3),2)
        for c in range(4,16) for d in range(4,16) if (c^d)>=4]
assert len(cols)==576
cols = np.array(cols,dtype=np.uint16)
bit = np.zeros((16,576),dtype=np.uint16)
for x in range(16):
    v = np.zeros(576,dtype=np.uint16)
    for j in range(4):
        if x>>j&1: v ^= cols[:,j]
    bit[x] = np.left_shift(np.uint16(1),v)
from functools import lru_cache
@lru_cache(None)
def images(a):
    t = np.zeros(576,dtype=np.uint16)
    for x in range(16):
        if a>>x&1: t |= bit[x]
    return norm[t]
@lru_cache(None)
def halfkey(a,b):
    u,v = images(a),images(b)
    lo = int(u.min())
    return lo | (int(v[u==lo].min())<<16), lo
def halves(s,f):
    j = (f&-f).bit_length()-1
    a = [0,0]
    while s:
        t = s&-s; s ^= t
        x = t.bit_length()-1
        y = (x&((1<<j)-1)) | ((x>>(j+1))<<j)
        a[(x&f).bit_count()%2] |= 1<<y
    return tuple(int(norm[v]) for v in a)
@lru_cache(None)
def canon(s):
    keys = []
    for f in range(4,32,4):
        a,b = halves(s,f)
        for x,y in ((a,b),(b,a)):
            mask,lo = halfkey(x,y)
            keys.append((lo,mask>>16,mask))
    return min(keys)[2]

def first(s):
    sites = [x for x in range(32) if s>>x&1]
    M = [sum((s>>(x^d))&1 for x in sites)//2 for d in range(4)]
    if max(M[1:])>=6:
        # Use one of three equal-site pairs in the row, plus a sixth d-pair.
        return 2
    for w,x,y,z in it.combinations(sites,4):
        d = w^x^y^z
        if d in (1,2,3) and M[d]-sum((s>>(v^d))&1 for v in (w,x,y,z))>=5:
            return 1
    return 0

saved = []
for m in (3,4):
    hist = Counter()
    for i,r in enumerate(R):
        s = r if m==4 else 0xffffffff^r
        sites = [x for x in range(32) if s>>x&1]
        for perm in maps:
            h = canon(sum(1<<perm[x] for x in sites))
            hist[i,h] += 1
    assert len({h for i,h in hist})==len(hist)
    stage = Counter()
    for (i,h),w in sorted(hist.items()):
        j = first(h)
        stage[j,"orbits"] += 1
        stage[j,"rep_planes"] += w
        if not j: saved.append((m,i,h,w))
    print("m",m,"residual-set/plane orbits",len(hist),
          "screens (0=unresolved, 1=four distinct, 2=six pairs):",sorted(stage.items()))
np.save("pair_plane_cases.npy",np.array(saved,dtype=np.int64))
print("saved cases",len(saved),"compilers",[(k,shutil.which(k)) for k in ("c++","g++","clang++")])
```


