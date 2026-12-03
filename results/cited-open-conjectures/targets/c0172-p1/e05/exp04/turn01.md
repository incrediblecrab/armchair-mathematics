```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip, json, tempfile
import numpy as np

# Each face is an oriented walk on the sphere. Poles 0,1; matched tips 23,45.
seed = [(0,2,3), (1,3,2), (0,3,1,4), (0,4,5), (1,5,4), (0,5,1,2)]

def rotations(faces):
    n = 1 + max(map(max, faces))
    rot = [{} for _ in range(n)]
    for f in faces:
        for i,v in enumerate(f):
            a,b = f[i-1],f[(i+1)%len(f)]
            assert a not in rot[v]
            rot[v][a] = b
    assert n - sum(map(len,rot))//2 + len(faces) == 2
    for d in rot:
        a = next(iter(d))
        x = d[a]
        k = 1
        while x != a:
            x = d[x]
            k += 1
        assert k == len(d)
    return rot

def canonical(faces):
    rot = rotations(faces)
    bytype = {}
    deg = list(map(len,rot))
    for u,d in enumerate(rot):
        for v in d:
            bytype.setdefault((deg[u],deg[v]),[]).append((u,v))
    key = min(bytype, key=lambda k:(len(bytype[k]),k))
    best = None
    for r in (rot,[{b:a for a,b in d.items()} for d in rot]):
        for u,v in bytype[key]:
            order = [(u,v)]
            ids = {u:0}
            word = []
            for x,start in order:
                y = start
                word.append(deg[x])
                for _ in range(deg[x]):
                    if y not in ids:
                        ids[y] = len(ids)
                        order.append((y,x))
                    word.append(ids[y])
                    y = r[x][y]
            assert len(ids) == len(rot)
            w = bytes(word)
            if best is None or w < best:
                best = w
    return best

def assemblies():
    level = [(seed,[0]*6,[])]
    for step in (1,2,3):
        nex = {}
        for faces,owner,hist in level:
            n = max(map(max,faces))+1
            for i,f in enumerate(faces):
                if len(f) != 3:
                    continue
                # Opposite oriented seam. The other three bijections differ by
                # the leaf reflection fixing 0 and swapping 2<->3, 4<->5.
                for k in range(3):
                    a,b,c = (f[(k-j)%3] for j in range(3))
                    m = [a,n,b,c,n+1,n+2]
                    fs = faces[:i]+faces[i+1:]+[tuple(m[x] for x in t) for t in seed[1:]]
                    ow = owner[:i]+owner[i+1:]+[step]*5
                    key = canonical(fs)
                    if key not in nex:
                        nex[key] = fs,ow,hist+[(owner[i],(a,b,c))]
        level = list(nex.values())
        print("copies",step+1,"distinct sphere maps",len(level),flush=True)
    return level

pc = np.array([x.bit_count() for x in range(16)],dtype=np.uint8)

@lru_cache(None)
def component_words(k, subset):
    i = np.arange(4**k,dtype=np.uint32)
    a = np.zeros(len(i),dtype=np.uint8)
    for j in range(k):
        if subset >> j & 1:
            a |= (1 << ((i >> (2*j)) & 3)).astype(np.uint8)
    return a

@lru_cache(None)
def right_table(k, subset, threshold):
    a = component_words(k,subset)
    return tuple(int.from_bytes(np.packbits(pc[a|m] >= threshold,bitorder="little").tobytes(),"little")
                 for m in range(16))

def count_maps(faces):
    rot = rotations(faces)
    n = len(rot)
    N = [sum(1<<u for u in r) for r in rot]
    anchor = next(tuple(sorted(r)) for r in rot if len(r)==3)
    # This neighbor triple must be rainbow. Normalize it to 0,1,2 and
    # multiply by 4*3*2; no condition is imposed on the center's color.
    fixed = sum(1<<v for v in anchor)
    free = [v for v in range(n) if not fixed>>v&1]
    kl = (len(free)+1)//2
    def score(L):
        rem = ((1<<n)-1) ^ (fixed | sum(1<<v for v in L))
        return sum(8 - min(7,len(r)) for s,r in zip(N,rot) if not s&rem)
    L = max(combinations(free,kl),key=score)
    R = tuple(v for v in free if v not in L)
    eligible = np.ones(4**kl,dtype=bool)
    mixed = []
    common = (1 << (4**len(R)))-1
    for r in rot:
        t = min(len(r),3)
        lm = sum(1<<j for j,v in enumerate(L) if v in r)
        rm = sum(1<<j for j,v in enumerate(R) if v in r)
        am = sum(1<<j for j,v in enumerate(anchor) if v in r)
        masks = component_words(kl,lm) | am
        if not rm:
            eligible &= pc[masks] >= t
        elif not lm:
            common &= right_table(len(R),rm,t)[am]
        else:
            mixed.append((masks,right_table(len(R),rm,t)))
    inds = np.flatnonzero(eligible).tolist()
    cols = [m[inds].tolist() for m,_ in mixed]
    tabs = [t for _,t in mixed]
    total,witness = 0,None
    for pos,i in enumerate(inds):
        bits = common
        for col,tab in zip(cols,tabs):
            bits &= tab[col[pos]]
            if not bits:
                break
        total += bits.bit_count()
        if bits and witness is None:
            h = (bits & -bits).bit_length()-1
            w = [-1]*n
            for j,v in enumerate(anchor):
                w[v] = j
            for vs,z in ((L,i),(R,h)):
                for j,v in enumerate(vs):
                    w[v] = (z>>(2*j))&3
            assert all(len({w[u] for u in r}) >= min(len(r),3) for r in rot)
            witness = w
    return 24*total,witness

ns = rotations(seed)
for q in (4,5):
    x = sum(all(len({w[u] for u in r}) >= min(3,len(r)) for r in ns)
            for w in product(range(q),repeat=6))
    print("isolated seed",q,"colors:",x)
assert count_maps(seed)[0] == 0

level = assemblies()
records = []
for fs,ow,hist in level:
    assert Counter(map(len,fs)) == {3:10,4:8}
    d = Counter()
    for j,(parent,_) in enumerate(hist,1):
        d[parent] += 1
        d[j] += 1
    shape = "claw" if max(d.values())==3 else "path"
    cnt,w = count_maps(fs)
    records.append(dict(shape=shape,faces=fs,history=hist,count=cnt,witness=w))
for shape in ("path","claw"):
    rr = [r for r in records if r["shape"]==shape]
    hh = Counter(r["count"] for r in rr)
    print(shape,"maps",len(rr),"uncolorable",hh[0],"distinct counts",len(hh),
          "smallest count:frequency",sorted(hh.items())[:12],"maximum",max(hh))
    print("minimum example",min(rr,key=lambda r:r["count"])["history"])
out = Path(tempfile.mkdtemp(prefix="matchedtip-",dir=".")) / "assemblies.json.gz"
with gzip.open(out,"wt") as f:
    json.dump(records,f,separators=(",",":"))
print("assembly data",str(out),flush=True)
```
