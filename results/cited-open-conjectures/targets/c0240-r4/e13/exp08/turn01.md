```python
from collections import Counter, defaultdict
from math import gcd
import numpy as np

def patterns(n, L):
    L = set(L)
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    classes = {}
    for ab in [None] + [(a,b) for a in sorted(L) for b in sorted(set(range(n))-L)]:
        B = L if ab is None else (L-{ab[0]}) | {ab[1]}
        key = min(tuple(sorted(u*(x-y) % n for x in B)) for u in units for y in B)
        if key not in classes:
            classes[key] = (ab, sorted(B), [])
        classes[key][2].append(ab)
    return list(classes.values())

def rot(p, s, n):
    s %= n
    return ((p << s) & ((1 << n)-1)) | (p >> (n-s))

def points(p):
    while p:
        b = p & -p
        yield b.bit_length()-1
        p ^= b

def histogram(n, B):
    full = (1 << n)-1
    base = sum(1 << x for x in B)
    blocks = [rot(base, t, n) for t in range(n)]
    allow = [full ^ sum(1 << t for t,T in enumerate(blocks) if T >> x & 1)
             for x in range(n) if x not in B]
    if n == 21:
        v = np.array([full], dtype=np.uint32)
        for A in allow:
            v = np.concatenate((v, v & A))
        k, w = np.unique(v, return_counts=True)
        H = dict(zip(k.tolist(), w.tolist()))
    else:
        H = {full: 1}
        for A in allow:
            d = H.copy()
            for p,w in H.items():
                z = p & A
                d[z] = d.get(z, 0) + w
            H = d
    assert sum(H.values()) == 1 << (n-len(B)) and all(p & 1 for p in H)
    return blocks, H

def screen21(H):
    n = 21
    allw, reps = {}, defaultdict(list)
    for p,w in H.items():
        if p in allw:
            assert allw[p] == w
            continue
        O = {rot(p, t, n) for t in range(n)}
        assert all(H[z] == w for z in O if z & 1)
        reps[p.bit_count()].append(min(O))
        allw.update(dict.fromkeys(O, w))
    assert sum(p.bit_count()*w for p,w in allw.items()) == n*(1 << 16)
    masks = np.fromiter(allw, dtype=np.int32)
    weights = np.fromiter(allw.values(), dtype=np.int32)
    sizes = np.fromiter(map(int.bit_count, allw), dtype=np.int8)
    peaks, survivors = {}, Counter()
    for m, R in sorted(reps.items()):
        if m < 3:
            continue
        k, w = masks[sizes >= m], weights[sizes >= m]
        total = int(w.sum())
        if 2*m > n:
            val = [(total,p) for p in R]
        elif len(k)*len(R) < 4000000:
            val = [(int(w[(k & p) != 0].sum()),p) for p in R]
        else:
            z = np.zeros(1 << n, dtype=np.int32)
            z[k] = w
            for i in range(n):
                b = z.reshape(-1, 2, 1 << i)
                b[:,1,:] += b[:,0,:]
            val = [(total-int(z[((1 << n)-1)^p]),p) for p in R]
        peaks[m] = max(val)
        survivors[m] = sum(v > 65536 for v,p in val)
    return peaks, +survivors, sum(len(R) for m,R in reps.items() if m >= 3)

def screen31(blocks,H):
    n = 31
    mass = Counter()
    triples = []
    for p,w in H.items():
        m = p.bit_count()
        mass[m] += w
        if m == 3:
            triples.append(p)
    tail = {m:sum(w for j,w in mass.items() if j >= m) for m in mass}
    # w(P) for any nonempty mask is H[P rotated to put a witness at 0].
    # A pair contributes all its supersets except its exact doubleton profile.
    pair = [0] + [(1 << (n-(blocks[0] | blocks[d]).bit_count()))
                   - H.get(1 | (1 << d),0) for d in range(1,n)]
    assert pair[1:] == pair[:0:-1]
    scores = []
    for p in triples:
        _,a,b = points(p)
        v = (3*tail[3] - pair[a] - pair[b] - pair[b-a]
             + (1 << (n-(blocks[0] | blocks[a] | blocks[b]).bit_count())))
        scores.append((v,p))
    big3 = {min(rot(p,t,n) for t in range(n)) for v,p in scores if v > 1 << 25}
    bounds = {m:m*tail[m] for m in tail if m >= 4}
    return max(scores), len(big3), bounds, len(H), tail[3]

for n,L in [(21,[0,1,4,14,16]),(31,[0,1,3,8,12,18])]:
    C = patterns(n,L)
    print("ORDER",n,"classes",len(C),"labelled",sum(len(c[2]) for c in C), flush=True)
    records, survive, nr = [], [], 0
    for ab,B,aliases in C:
        blocks,H = histogram(n,B)
        if n == 21:
            peak,s,r = screen21(H)
            nr += r
            for m,(v,p) in peak.items():
                records.append((v,str(ab),m,tuple(points(p))))
            if s:
                survive.append((ab,dict(s)))
        else:
            (v,p),s,bounds,nh,t3 = screen31(blocks,H)
            records.append((v,str(ab),3,tuple(points(p))))
            records += [(v0,str(ab),m,()) for m,v0 in bounds.items()]
            rem = {m:v0 for m,v0 in bounds.items() if v0 > 1 << 25}
            if s or rem:
                survive.append((ab,s,rem))
            if ab is None or (0,10) in aliases:
                print("case",ab,"aliases",aliases,"star masks",nh,"star tail3",t3,
                      "peak3",v,tuple(points(p)),"higher bound",max(bounds.values()),flush=True)
    print("peak3",max(x for x in records if x[2] == 3),
          "peak4",max(x for x in records if x[2] == 4),
          "peak5+",max(x for x in records if x[2] >= 5),flush=True)
    print("survivors (higher m at n=31 are only incidence-screen survivors)",survive,
          "n21 anchor orbits",nr,flush=True)
```
