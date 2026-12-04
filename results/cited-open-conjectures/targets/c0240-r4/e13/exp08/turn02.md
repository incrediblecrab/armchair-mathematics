```python
from collections import Counter
import numpy as np

n = 21
full = (1 << n) - 1
limit = 1 << 16
L = {0, 1, 4, 14, 16}

def rot(p, t):
    return ((p << t) & full) | (p >> (n-t))

def pts(p):
    return tuple(i for i in range(n) if p >> i & 1)

def masks(B):
    base = sum(1 << x for x in B)
    blocks = [rot(base, t) for t in range(n)]
    v = np.array([full], dtype=np.int32)
    for x in sorted(set(range(n)) - B):
        allow = full ^ sum(1 << t for t,T in enumerate(blocks) if T >> x & 1)
        v = np.concatenate((v, v & allow))
    keys, counts = np.unique(v, return_counts=True)
    H = dict(zip(keys.tolist(), counts.tolist()))
    W, triples = {}, []
    for p,w in H.items():
        if p in W:
            continue
        O = {rot(p,t) for t in range(n)}
        assert all(H[z] == w for z in O if z & 1)
        W.update(dict.fromkeys(O,w))
        if p.bit_count() == 3:
            triples.append(min(O))
    assert sum(p.bit_count()*w for p,w in W.items()) == n*limit
    K = np.array(sorted(p for p in W if p.bit_count() >= 3), dtype=np.int32)
    return K, np.array([W[int(p)] for p in K], dtype=np.int32), sorted(triples)

def greedy_conflicts(p, k, w):
    # Match disjoint witness masks from two different single-anchor-bit buckets.
    bins = {1 << i: [] for i in pts(p)}
    for z,c in zip(k.tolist(), w.tolist()):
        if (z & p) in bins:
            bins[z & p].append((z,c))
    buckets = sorted(bins.values(),key=lambda g:-sum(c for z,c in g))
    left = sorted(buckets[0],key=lambda t:(t[0].bit_count(),t[0]))
    right = sorted(buckets[1],key=lambda t:(t[0].bit_count(),t[0]))
    remaining = dict(right)
    rightkeys = [z for z,c in right]
    match = 0
    for z,c in left:
        for y in rightkeys:
            if z & y or not remaining[y]:
                continue
            d = min(c,remaining[y])
            assert not (z & y)
            remaining[y] -= d
            match += d
            c -= d
            if not c:
                break
    return match

for ab in [None,(0,3),(0,10),(1,2),(1,5),(1,7),(1,10)]:
    B = L if ab is None else (L-{ab[0]}) | {ab[1]}
    K,W,R = masks(B)
    sizes = np.array([int(p).bit_count() for p in K],dtype=np.int8)
    raw = {p:int(W[(K & p) != 0].sum()) for p in R}
    hard = [p for p in R if raw[p] > limit]
    print("switch",ab,"triple orbits",len(R),"raw peak",
          max((v,pts(p)) for p,v in raw.items()),"over",len(hard),flush=True)
    if not hard:
        continue
    allowed3 = {rot(p,t) for p in hard for t in range(n)}
    keep = (sizes > 3) | np.isin(K,np.array(sorted(allowed3),dtype=np.int32))
    k,w = K[keep],W[keep]
    reduced, after, final = [], [], []
    for p in hard:
        inside = (k & p) != 0
        v = int(w[inside].sum())
        reduced.append((v,pts(p),raw[p]))
        if v > limit:
            d = greedy_conflicts(p,k[inside],w[inside])
            after.append((v-d,pts(p),v,d))
            if v-d > limit:
                final.append(pts(p))
    print("  after deleting impossible triples: peak(anchor,raw)",max(reduced),
          "over",len(after),"postmatching peak",max(after,default=None),
          "unresolved",final,flush=True)
```
