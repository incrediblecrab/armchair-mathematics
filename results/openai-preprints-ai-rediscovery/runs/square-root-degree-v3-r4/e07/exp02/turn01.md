```python
import numpy as np
from itertools import product
from functools import lru_cache
import random, time

rng = random.Random(160718)
start = time.monotonic()

def search(n, seed, budget):
    stop = time.monotonic() + budget
    H = n - 6
    U = (1 << n) - 1
    N = 1 << n
    by = {}
    ht, hv = [], []
    for digs in product(range(3), repeat=H):
        t = v = 0
        for d in digs:
            t, v = 2*t + (d != 2), 2*v + (d == 1)
        code = len(ht)
        ht.append(t << 6)
        hv.append(v << 6)
        k, h = t.bit_count(), v.bit_count()
        if 2 <= k <= 8:
            by.setdefault((k,h), []).append(code)
    by = {k:np.array(a, dtype=np.int32) for k,a in by.items()}
    lo = {}
    for t in range(64):
        v = t
        while True:
            m = sum(1 << x for x in range(64) if x & t == v)
            lo.setdefault((t.bit_count(),v.bit_count()), []).append((t,v,m))
            if not v: break
            v = (v-1) & t
    lo = {k:(a,np.array([m for t,v,m in a], dtype=np.uint64)) for k,a in lo.items()}

    @lru_cache(1024)
    def face(t,v):
        b = 1 << v
        free = U ^ t
        while free:
            bit = free & -free
            b |= b << bit
            free ^= bit
        return b

    f0 = (face(1,0) if seed == "dict" else
          sum(face(127,v) for v in range(128) if v.bit_count() <= 3))
    a0 = ((64,) + (0,)*(n-1) if seed == "dict" else (20,)*7 + (0,)*(n-7))
    root = (f0,a0,())
    best = root
    bestval = sum(a0)

    def options(f, tabu):
        q = np.frombuffer(f.to_bytes(N//8,"little"),dtype="<u8")
        for j in range(H):
            r = q.reshape(-1,2,3**j)
            a,b = r[:,0,:],r[:,1,:]
            q = np.stack((a,b,a & b),axis=1).reshape(-1)
        rows = {}
        for key,ids in by.items():
            qs = q[ids]
            nz = qs != 0
            if nz.any():
                rows[key] = (ids[nz],qs[nz])
        out = []
        first = None
        for w in range(8,1,-1):
            if first is not None and w < first-2: break
            hits = []
            count = 0
            for (k,h),(ids,qs) in rows.items():
                pair = lo.get((8-k,w-h))
                if pair is None: continue
                a,m = pair
                ix = np.flatnonzero((qs[:,None] & m) == m)
                if ix.size:
                    hits.append((count,ix,ids,a))
                    count += ix.size
            if not count: continue
            draws = sorted(rng.sample(range(count),min(count,48 if first is None else 24)))
            p = 0
            lucky = []
            for j in draws:
                while p+1 < len(hits) and hits[p+1][0] <= j: p += 1
                offset,ix,ids,a = hits[p]
                i,l = divmod(int(ix[j-offset]),len(a))
                e = int(ids[i])
                t,v = ht[e] | a[l][0], hv[e] | a[l][1]
                if (t,min(v,t^v)) not in tabu: lucky.append((t,v,w))
            if lucky:
                if first is None: first = w
                out.extend(lucky)
        return out

    beam = [root]
    steps = 0
    expansions = 0
    while time.monotonic() < stop and bestval < 170:
        candidates = []
        # Periodic bottlenecks allow a downhill lineage to survive beam selection.
        width = 8
        heat = (2.8 if steps%13 in (7,8,9) else 0.85)
        for f,a,tr in beam:
            expansions += 1
            tabu = {(t,min(v,t^v)) for t,v in tr[-7:]}
            for t,v,w in options(f,tabu):
                aa = tuple(x + ((1 if v>>i & 1 else -1) if t>>i & 1 else 0)
                           for i,x in enumerate(a))
                score = sum(aa)
                key = score + heat*rng.gammavariate(1.0,1.0)
                candidates.append((key,score,aa,f,tr,t,v))
        if not candidates:
            beam = [best]
            continue
        def extend(c):
            _,score,aa,f,tr,t,v = c
            plus,minus = face(t,v),face(t,t^v)
            assert f & plus == plus and not f & minus
            return (f ^ plus ^ minus, aa, tr+((t,v),))
        leader = max(candidates,key=lambda c:c[1])
        if leader[1] > bestval:
            best = extend(leader)
            bestval = leader[1]
        candidates.sort(key=lambda c:-c[0])
        beam, profiles = [], set()
        for c in candidates:
            p = tuple(sorted(c[2]))
            if p not in profiles:
                beam.append(extend(c))
                profiles.add(p)
                if len(beam) == width: break
        steps += 1
        if steps % 28 == 0:
            beam = [best,root] if best[2] else [root]

    f,a,tr = best
    v = np.unpackbits(np.frombuffer(f.to_bytes(N//8,"little"),dtype=np.uint8),
                      bitorder="little").astype(np.int32)*2-1
    assert np.all(v == -v[::-1])
    for i in range(n):
        y = v.reshape(-1,2,1<<i)
        x,z = y[:,0,:].copy(),y[:,1,:].copy()
        y[:,0,:],y[:,1,:] = x+z,x-z
    assert tuple(int(v[1<<i])*64//N for i in range(n)) == a
    degree = max(int(s).bit_count() for s in np.flatnonzero(v))
    print("n,seed,expansions,depth,best64L,d:",n,seed,expansions,steps,bestval,degree,
          "\n64*singletons:",a,"\n(T,negative_mask) on + cylinder:",tr,flush=True)
    return bestval

for n,seed,budget in [(16,"maj7",62),(16,"dict",65),(18,"maj7",65),(18,"dict",65)]:
    if search(n,seed,budget) >= 170: break
```
