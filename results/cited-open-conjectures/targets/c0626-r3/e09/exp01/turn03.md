```python
from collections import Counter
from pathlib import Path
import numpy as np

path = Path("/tmp/egz24_tagorbits_i9sk4vbo.txt")
if path.is_file():
    cases = [(a[0], tuple(map(int, a[1:]))) for a in map(str.split, path.read_text().splitlines())]
    assert len(cases) == 77
else:
    cases = [
        ("03343443", (0,3,3,4,3,64,1024,3)),
        ("11133555", (1,1,1,33,3,5,1280,1280)),
        ("11133555", (1,1,1,33,258,5,5,1280)),
        ("11133555", (1,1,1,33,258,1280,1280,1280)),
        ("11133555", (1,1,1,4368,3,80,1280,20480)),
        ("11153355", (1,1,1,5,18,528,80,80)),
        ("22333344", (2,2,3,3,3,3,64,1024)),
        ("33333333", (3,3,3,3,3,48,768,12288)),
        ("11151555", (1,1,1,5,1,5,5,545)),
        ("11151555", (1,1,1,5,1,80,1280,20480)),
        ("11151555", (1,1,1,80,1,80,1280,1280)),
    ]
print("tag classes available", len(cases), flush=True)

W = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)
def pop(x):
    return W[x&255] + W[(x>>8)&255] + W[(x>>16)&255]
def pivots(rows):
    d = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in d:
                d[j] = r
                break
            r ^= d[j]
    return d

n = 17
z = np.arange(1<<n, dtype=np.uint32)
degree = pop(z)
R = np.flatnonzero(degree == 11)
mask = (1<<n)-1
def anf(y):
    a = y.copy()
    for j in range(n):
        v = a.reshape(-1,2,1<<j)
        v[:,1,:] ^= v[:,0,:]
    return a

def certify(labels, inds, h):
    H = [0]*24
    for j in range(3):
        for k,i in enumerate(inds[:-1]):
            H[i] |= ((h>>(n*j+k))&1)<<j
        low_total = sum((a>>j)&1 for a,t in labels)
        assert not low_total%2
        H[23] |= (((low_total//2) ^ sum((b>>j)&1 for b in H[:23]))&1)<<j
    S = [tuple(((a>>j)&1)+2*((b>>j)&1) for j in range(3))+(t&1,t>>1)
         for (a,t),b in zip(labels,H)]
    assert all(sum(g[j] for g in S)%m == 0 for j,m in enumerate((4,4,4,2,2)))
    F = np.zeros((13,4,4,4,2,2),dtype=np.int64)
    F[(0,)*6] = 1
    for i,g in enumerate(S[:-1]):
        for k in range(min(i+1,12),0,-1):
            F[k] += np.roll(F[k-1],g,axis=(0,1,2,3,4))
    f = int(F[12,0,0,0,0,0])
    assert f == 0
    print("CANDIDATE", S[:-1], "appended", S[-1], "F(12,0)", f, flush=True)

def test(ps, hist):
    labels = [(a,t) for a,b in enumerate(hist) for t in range(4) for _ in range((b>>(4*t))&15)]
    assert [sum(a==i for a,t in labels) for i in range(8)] == list(map(int,ps))
    assert len(labels)==24
    piv = {}; free = []; inds = []
    for i,(a,t) in enumerate(labels):
        c,b = 8|a|(t<<4), 1<<i
        while c:
            j = c.bit_length()-1
            if j not in piv:
                piv[j] = c,b
                break
            u,v = piv[j]; c ^= u; b ^= v
        if not c:
            free.append(b); inds.append(i)
    assert len(free)==18 and inds[-1]==23
    x = np.zeros(1<<n,dtype=np.uint32)
    for j,b in enumerate(free[:-1]):
        k = 1<<j
        x[k:2*k] = x[:k]^b
    forbidden = (pop(x)&7)==4
    bad = np.flatnonzero(forbidden).astype(np.uint32)
    C = []
    for j in range(3):
        m = sum(1<<i for i,(a,t) in enumerate(labels) if (a>>j)&1)
        C.append((pop(x&m)&2)==0)
    base = anf(forbidden & C[0] & C[1] & C[2])
    assert not base[degree>=12].any()
    A = np.empty((len(R),52),dtype=np.uint8)
    A[:,0] = base[R]
    for j in range(3):
        b = anf(forbidden & C[(j+1)%3] & C[(j+2)%3])
        assert not b[degree>10].any()
        for k in range(n):
            bit = 1<<k
            A[:,1+n*j+k] = ((R&bit)!=0) & b[R^bit]
    d = pivots(int.from_bytes(r.tobytes(),"little") for r in np.packbits(A,axis=1,bitorder="little"))
    rank = len(d) - int(0 in d)
    if 0 in d:
        return ("inconsistent degree 11",rank)
    def complete(y):
        for k,r in sorted(d.items()):
            if (r&y).bit_count()&1:
                y |= 1<<k
        return y>>1
    h0 = complete(1)
    B = [complete(1<<k) for k in range(1,52) if k not in d]
    def hits(h):
        y = bad
        for j in range(3):
            y = y[C[j][y] ^ ((pop(y&((h>>(n*j))&mask))&1)!=0)]
        return y
    forced = hits(h0)
    parts = pivots((b>>(n*j))&mask for b in B for j in range(3))
    for r in parts.values():
        forced = forced[(pop(forced&r)&1)==0]
    if len(forced):
        return ("forced forbidden subset",rank,len(forced))
    if len(B)>18:
        print("UNRESOLVED", ps, hist, "dimension",len(B),flush=True)
        return ("remaining large family",rank)
    active = np.arange(1<<len(B),dtype=np.uint32)
    witnesses = 0
    while active.size:
        seed = int(active[0])
        h = h0
        for i,b in enumerate(B):
            if (seed>>i)&1: h ^= b
        hit = hits(h)
        if not hit.size:
            certify(labels,inds,h)
            return ("MISS",rank)
        y = int(hit[0]); witnesses += 1
        keep = np.zeros(active.shape,dtype=bool)
        for j in range(3):
            r = sum(((((b>>(n*j))&y).bit_count())&1)<<i for i,b in enumerate(B))
            keep |= (pop((active^seed)&r)&1)!=0
        assert not keep[0]
        active = active[keep]
    return ("all lifts hit",rank,witnesses)

summary = Counter()
for ps,hist in cases:
    result = test(ps,hist)
    summary[(ps,result[:2])] += 1
print("degree-11 and exact-lift outcomes")
for key,count in sorted(summary.items()):
    print(*key, "classes",count)
```
