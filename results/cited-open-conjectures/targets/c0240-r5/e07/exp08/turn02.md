```python
import numpy as np
from itertools import product

def run(m, h, B, split_rows):
    n = m*h
    full = (1 << n) - 1
    star = 1 << (n-len(B))
    T = [{((x+a) % m, (y+b) % h) for a,b in B}
         for y in range(h) for x in range(m)]
    assert len(set(map(frozenset,T))) == n
    pinned = T[0] | T[m]
    free = [(x,y) for x in range(m) for y in range(h) if (x,y) not in pinned]
    split = [p for p in free if p[0] in split_rows]
    rest = [p for p in free if p not in split]
    kill = {p: np.uint64(sum(1 << i for i,t in enumerate(T) if p in t)) for p in free}
    universe = np.uint64(full)
    lut = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

    def pop(k):
        if hasattr(np, "bitwise_count"):
            return np.bitwise_count(k)
        return lut[np.ascontiguousarray(k).view(np.uint8).reshape(-1,8)].sum(1,dtype=np.uint8)

    def rot(k,d):
        return ((k << np.uint64(m*d)) & universe) | (k >> np.uint64(n-m*d))

    def advance(k,w,p):
        z = k & (universe ^ kill[p])
        if np.array_equal(k,z):
            return k,w*2
        keys = np.concatenate((k,z))
        vals = np.concatenate((w,w))
        ix = np.argsort(keys,kind="stable")
        keys = keys[ix]
        starts = np.r_[0,np.flatnonzero(keys[1:] != keys[:-1])+1]
        return keys[starts],np.add.reduceat(vals[ix],starts)

    shape = (n+1,n+1,2)
    bins = int(np.prod(shape))
    mass = np.zeros(bins,dtype=np.int64)
    distinct = np.zeros_like(mass)
    total = peak = 0

    for u in range(1 << len(split)):
        initial = universe
        need = []
        for j,p in enumerate(split):
            if (u >> j) & 1:
                need.append(kill[p])
            else:
                initial &= universe ^ kill[p]
        k = np.array([initial],dtype=np.uint64)
        w = np.array([1],dtype=np.int64)
        for p in rest:
            k,w = advance(k,w,p)
            peak = max(peak,len(k))
        total += int(w.sum())
        a = pop(k & rot(k,1))
        assert np.all(a > 0)
        ok = np.ones(len(k),dtype=bool)
        for d in range(2,h//2+1):
            ok &= (k & rot(k,d)) != 0
        k,w,a = k[ok],w[ok],a[ok]
        idx = ((pop(k).astype(np.intp)*(n+1)+a)*2 +
               (k != rot(k,1)))
        # Every integer sum is below 2^53, so bincount is exact here.
        mass += np.bincount(idx,weights=w,minlength=bins).astype(np.int64)
        # A signature can occur in multiple buckets. Count it only in
        # the bucket of the union of its witnesses, its least realization.
        least = np.ones(len(k),dtype=bool)
        for mask in need:
            least &= (k & mask) != 0
        distinct += np.bincount(idx[least],minlength=bins)
        if split and (u+1) % 16 == 0:
            print(n,"buckets",u+1,"/",1<<len(split),"peak",peak,flush=True)

    assert total == 1 << len(free)
    mass = mass.reshape(shape)
    distinct = distinct.reshape(shape)
    H, O = [0]*(n+1), [0]*(n+1)
    for i,j,v in zip(*np.nonzero(distinct)):
        i,j,v = int(i),int(j),int(v)
        q,rem = divmod(n*int(distinct[i,j,v]), j*(h if v else 1))
        assert not rem
        O[i] += q
        q,rem = divmod(n*int(mass[i,j,v]),j)
        assert not rem
        H[i] += q
    assert np.array_equal(mass>0,distinct>0)
    P = [int(x) for x in mass.sum(axis=(1,2))]
    # A minimum signature R contains the endpoints of some unit vertical
    # pair. In the union bound for hitting R, subtract the double count
    # for those endpoints. P is exactly the required pinned-pair histogram.
    bounds = []
    for r in range(1,n+1):
        if H[r]:
            single,rem = divmod(sum(i*H[i] for i in range(r,n+1)),n)
            assert not rem
            ub = min(sum(H[r:]), r*single-sum(P[r:]))
            bounds.append((r,ub))
    rows = sorted({x for x,y in B})
    good = 0
    for local in product(range(1 << h),repeat=len(rows)):
        row = dict(zip(rows,local))
        good += 2*sum(all((row[x] >> ((y+d)%h)) & 1 for x,y in B)
                      for d in range(h)) > h
    print(n,"eligible orbits",sum(O),"eligible sets",sum(H),"pinned eligible",sum(P),
          "majority lower",good << (n-h*len(rows)),"star",star,flush=True)
    print("r,orbits,sets,pinned-pair sets",[(i,O[i],H[i],P[i]) for i in range(n+1) if H[i]],flush=True)
    print("largest upper bounds by minimum r",sorted(bounds,key=lambda t:-t[1])[:10],flush=True)

run(7,5,{(0,0),(0,1),(1,0),(1,2)},set())
run(13,3,{(0,0),(0,1),(1,0),(3,1),(9,2)},{11,12})
```
