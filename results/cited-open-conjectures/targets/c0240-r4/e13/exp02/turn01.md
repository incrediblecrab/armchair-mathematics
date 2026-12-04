```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd

triples = list(combinations_with_replacement(range(9), 3))

def points(kind, m, a, b):
    if kind == "432":
        return 4*m, (0, m, 2*m, 3*m, *(1+j*m for j in range(4) if j != b),
                     a, (a+2*m) % (4*m))
    n = 3*m
    tail = ((1, 1+m, a, a+m, b+m, b+2*m) if kind == "3222"
            else (1, 1+m, 1+2*m, a, a+m, b))
    return n, (0, m, 2*m, *(v % n for v in tail))

def signature(n, d):
    labels = {}
    return bytes(labels.setdefault((d[i]+d[j]+d[k]) % n, len(labels))
                 for i,j,k in triples)

def members(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def census(n, d, audit=False):
    assert len(set(d)) == 9
    full = (1 << n)-1
    blocks = [sum(1 << ((v+t) % n) for v in d) for t in range(n)]
    assert len(set(blocks)) == n
    coord = {(v-u) % n for v in d for u in d}
    single = {v: sum(1 << ((v-z) % n) for z in d) for v in coord}
    holes = {}
    for u in d:
        sub = [(0, full)]
        for z in d:
            v = (z-u) % n
            bit, mask = 1 << v, single[v]
            sub += [(x | bit, p & mask) for x,p in sub]
        holes.update(sub)
    if audit:
        direct = {}
        for t, block in enumerate(blocks):
            if block & 1:
                x = block
                while True:
                    direct[x] = sum(1 << s for s,c in enumerate(blocks) if x & ~c == 0)
                    if not x:
                        break
                    x = (x-1) & block
        assert direct == holes
    w = Counter(holes.values())
    anchors = {}
    for x,p in holes.items():
        if x & 1 and p.bit_count() >= 3:
            if p not in anchors or (x.bit_count(), x) < (anchors[p].bit_count(), anchors[p]):
                anchors[p] = x
    weights = [(q, q.bit_count(), h) for q,h in w.items()]
    peaks, oversized = {}, []
    for p,x in anchors.items():
        k = p.bit_count()
        size = sum(h for q,j,h in weights if j >= k and q & p)
        if k not in peaks or size > peaks[k][0]:
            peaks[k] = (size, members(x), members(p))
        if size > 512:
            oversized.append((size, members(x), members(p)))
    r = max((blocks[0] & c).bit_count() for c in blocks[1:])
    return peaks, sorted(oversized, reverse=True), len(holes), len(anchors), r

def affine_map(n, d, other):
    target = set(other)
    for u in range(1, n):
        if gcd(u,n) == 1:
            for t in other:
                if {(u*x+t) % n for x in d} == target:
                    return u,t
    return None

seeds = [("432",8,4,0), ("432",8,4,3), ("3222",10,5,6), ("3321",10,3,7)]
cache = {}
for key in seeds:
    n,d = points(*key)
    ans = census(n,d,True)
    cache.setdefault(signature(n,d), (key, ans))
    peaks,over,nh,na,r = ans
    print("seed",key,"D",sorted(d),"max overlap",r,"distinct holes",nh,
          "normalized anchor masks",na,"peak by k",{k:v[0] for k,v in sorted(peaks.items())},
          "max (pool,X,shifts)",max(peaks.values()),"oversized",len(over),flush=True)

n,d = points(*seeds[0])
print("seed phase affine map (u,t):",affine_map(n,d,points(*seeds[1])[1]))

for kind,m in [("432",8), ("3222",10), ("3321",10)]:
    n = (4 if kind=="432" else 3)*m
    params = ((a,j) for a in range(n) if a%m not in (0,1) for j in (0,3)) if kind=="432" else (
        (a,b) for a in range(n) if a%m not in (0,1)
        for b in range(n) if b%m not in (0,1,a%m))
    types, peaks, bad, count = set(), {}, [], 0
    for a,b in params:
        key = (kind,m,a,b)
        _,d = points(*key)
        sig = signature(n,d)
        count += 1
        if sig in types:
            continue
        types.add(sig)
        if sig not in cache:
            cache[sig] = key, census(n,d)
        rep,(pk,over,nh,na,r) = cache[sig]
        for k,v in pk.items():
            if k not in peaks or v[0] > peaks[k][0]:
                peaks[k] = (v[0],rep,v[1],v[2])
        if over:
            bad.append((rep,len(over),over[0]))
    print("all phases",kind,"m",m,"parameter tuples",count,"labeled types",len(types),
          "peak by k",{k:v[0] for k,v in sorted(peaks.items())},
          "max (pool,parameters,X,shifts)",max(peaks.values()),
          "oversized types",len(bad),"examples",bad[:3],flush=True)
```
