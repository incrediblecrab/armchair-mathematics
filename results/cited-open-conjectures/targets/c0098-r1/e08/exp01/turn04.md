```python
from itertools import combinations
from collections import Counter
import numpy as np

def audit(p):
    pts = [(x,y) for y in range(1,p) for x in range(p)]
    idx = {q:i for i,q in enumerate(pts)}
    n = len(pts)
    full = (1 << n)-1
    mul = [[idx[((x+y*u)%p,y*v%p)] for u,v in pts] for x,y in pts]
    inv = [row.index(0) for row in mul]
    left = mul
    right = list(zip(*mul))
    split = n//2
    lowmask = (1 << split)-1

    def lut(perm):
        def half(seq):
            t = [0]
            for j in seq:
                t += [a | (1 << j) for a in t]
            return t
        return half(perm[:split]),half(perm[split:])

    def span(S):
        H, stack = {0}, [0]
        while stack:
            a = stack.pop()
            for s in S:
                b = mul[s][a]
                if b not in H:
                    H.add(b)
                    stack.append(b)
        return tuple(sorted(H))

    subgroups, stack = {(0,)}, [(0,)]
    while stack:
        H = stack.pop()
        for g in range(n):
            if g not in H:
                K = span((*H,g))
                if K not in subgroups:
                    subgroups.add(K)
                    stack.append(K)
    proper = sorted(H for H in subgroups if len(H)<n)

    # Every nonempty proper T, modulo right translation for WT.
    # The inverses of these representatives cover T modulo left translation for TW.
    rt = list(map(lut,right))
    seen = bytearray(1 << n)
    reps = []
    weight = 0
    for m in range(1,full):
        if not seen[m]:
            orbit = {lo[m & lowmask] | hi[m >> split] for lo,hi in rt}
            for a in orbit:
                seen[a] = 1
            weight += len(orbit)
            reps.append(m)
    assert weight == full-1
    il,ih = lut(inv)
    ireps = [il[m & lowmask] | ih[m >> split] for m in reps]

    def arraylut(perm):
        return tuple(np.asarray(z,dtype=np.uint32) for z in lut(perm))
    def move(z,tabs):
        lo,hi = tabs
        return lo[z & lowmask] | hi[z >> split]

    reps,ireps = (np.array(r,dtype=np.uint32) for r in (reps,ireps))
    lt = list(map(arraylut,left))
    L = np.stack([move(reps,t) for t in lt])
    R = np.stack([move(ireps,arraylut(t)) for t in right])
    pc = np.zeros(1 << n,dtype=np.uint8)
    for i in range(n):
        pc[1<<i:2<<i] = 1+pc[:1<<i]
    sizes = pc[reps]
    assert np.array_equal(sizes,pc[ireps])

    def boundary(table,S):
        image = table[S[0]].copy()
        for s in S[1:]:
            image |= table[s]
        b = pc[image]-sizes
        b[image==full] = 255
        return int(b.min())

    hist = Counter()
    witnesses = {}
    records = {}
    for size in range(2,5):
        for tail in combinations(range(1,n),size-1):
            S = (0,)+tail
            if len(span(S))!=n:
                continue
            bl,br = boundary(L,S),boundary(R,S)
            assert bl==br
            HL,HR = [],[]
            for H in proper:
                a = len({mul[s][h] for s in S for h in H})
                b = len({mul[h][s] for s in S for h in H})
                if a<n and a-len(H)==bl:
                    HL.append(H)
                if b<n and b-len(H)==br:
                    HR.append(H)
            key = bool(HL),bool(HR)
            assert any(key),(p,S,bl)
            hist[size,key] += 1
            records[S] = bl,HL,HR
            if not all(key) and key not in witnesses:
                witnesses[key] = ([pts[s] for s in S],bl,
                                  [[pts[h] for h in H] for H in HL+HR])
    for S,(b,hl,hr) in records.items():
        assert records[tuple(sorted(inv[s] for s in S))] == (b,hr,hl)
    print("p, T orbits, labeled T, counts by (|W|,(left subgroup,right subgroup)):",
          p,len(reps),weight,sorted(hist.items()),flush=True)
    print("one-sided examples (W, minimum boundary, minimizing subgroups):",
          witnesses,flush=True)

    if p==5:
        W = [idx[t] for t in ((0,1),(1,1),(0,4))]
        H = span(W)
        h = sum(1 << a for a in H)
        j = full ^ h
        assert len(H)==10 and j in {
            sum(1 << mul[a][g] for a in H) for g in range(n) if g not in H}
        def product(z):
            return move(z,lt[W[0]]) | move(z,lt[W[1]]) | move(z,lt[W[2]])
        hist = Counter()
        for start in range(1,full+1,8192):
            z = np.arange(start,min(start+8192,full+1),dtype=np.uint32)
            A,B = product(z&h),product(z&j)
            AB = product(z)
            assert np.all((A&j)==0) and np.all((B&h)==0) and np.all((A|B)==AB)
            # X=W^{-1} consists of three noncollinear coefficient points.
            assert np.all(pc[AB]>=np.minimum(p,pc[z]+1))
            used = (A!=0).astype(np.uint8)+(B!=0)
            filled = (A==h).astype(np.uint8)+(B==j)
            code,count = np.unique(3*used+filled,return_counts=True)
            hist.update({divmod(int(a),3):int(b) for a,b in zip(code,count)})
        assert sum(hist.values())==full
        print("proper generated subgroup example: all Y by (#occupied,#filled right cosets):",
              sorted(hist.items()),flush=True)

for p in (3,5):
    audit(p)
```
