```python
from functools import lru_cache
from itertools import combinations, product
from random import Random
import numpy as np

Q = list(product((5, 9), repeat=3))  # final column numerators, denominator 4
rng = Random(261123782)

def make_engine(m):
    owned = ((np.arange(1 << m) >> np.arange(m)[:, None]) & 1).astype(np.int16)
    dc, rc = 1 - 3 * owned, 1 - 2 * owned
    low = np.zeros((3, 256), dtype=np.uint32)
    upper = []
    for i in range(3):
        for h in range(27):
            mask = sum((h // 3**j % 3 == i) << j for j in range(3))
            low[i] |= (((np.arange(256, dtype=np.uint32) >> mask) & 1) << h)
        upper.append(np.array([
            sum((h // 3**j % 3 == i) << j for j in range(m-3))
            for h in range(3**(m-3))
        ], dtype=np.intp))

    @lru_cache(1200)
    def row(i, values):
        v = np.array(values, dtype=np.int16)[:, None]
        d = np.cumsum(dc * v, axis=0, dtype=np.int16)
        r = np.maximum.accumulate(np.maximum(0, rc * v), axis=0)
        fair = (d <= 3*r).all(axis=0)
        left, right = 4*(3*r[-1]-d[-1]), 2*d[-1]
        tables = np.packbits(np.stack((fair, fair & (left < 5) & (5 < right),
                                      fair & (left < 9) & (9 < right))),
                             axis=1, bitorder='little')
        chunks = low[i][tables[:, upper[i]]].astype('<u4', copy=False)
        return tuple(int.from_bytes(x.tobytes(), 'little') for x in chunks)

    def evaluate(rows):
        a,b,c = (row(i, x) for i,x in enumerate(rows))
        f = a[0] & b[0] & c[0]
        def survivors(x,y,z):
            return (f & ~((x & y) | ((x | y) & z))).bit_count()
        counts = tuple(survivors(a[1+(x==9)], b[1+(y==9)], c[1+(z==9)])
                       for x,y,z in Q)
        robust = survivors(a[1]|a[2], b[1]|b[2], c[1]|c[2])
        return f.bit_count(), counts, robust
    return evaluate

def direct(cols, q4):
    # Independent state enumeration, scaled by four, using only the repair definition.
    layer = [((0,0,0), (0,0,0))]
    totals = [0,0,0]
    sizes = [1]
    extension_parents = 0
    for t,col in enumerate([tuple(4*x for x in c) for c in cols] + [q4]):
        totals = [s+x for s,x in zip(totals,col)]
        nxt = []
        for own, repair in layer:
            children = 0
            for j in range(3):
                o = tuple(own[i] + (col[i] if i == j else 0) for i in range(3))
                r = tuple(max(repair[i], -col[i] if i == j else col[i]) for i in range(3))
                if all(3*(o[i]+r[i]) >= totals[i] for i in range(3)):
                    nxt.append((o,r))
                    children += 1
            if t == len(cols):
                extension_parents += int(children != 0)
        layer = nxt
        sizes.append(len(layer))
    return sizes, extension_parents

for m in (7,8,9):
    evaluate = make_engine(m)
    best = {}
    stats = {}
    def submit(cols, group):
        rows = tuple(zip(*cols))
        f, counts, robust = evaluate(rows)
        s = min(counts)
        assert 0 <= robust <= s <= f
        rec = (s, f, robust, Q[counts.index(s)], rows, counts)
        st = stats.setdefault(group, [0,0,0,0,3**m])
        st[0] += 1
        st[1] += (s < f)       # at least one history killed
        st[2] += (robust == 0) # survives the necessary-condition screen
        st[3] += (s == 0)
        st[4] = min(st[4],robust)
        for label in ('count','fraction'):
            key = group,label
            old = best.get(key)
            if (old is None or
                (label == 'count' and (s,f) < old[:2]) or
                (label == 'fraction' and (s*old[1],s) < (old[0]*f,old[0]))):
                best[key] = rec
        if s == 0:
            layers, parents = direct(cols, rec[3])
            assert parents == layers[-1] == 0
            print("COUNTEREXAMPLE", rows, "q4", rec[3], "layers", layers, flush=True)
            raise SystemExit

    # Exhaust every ordering in this family up to swapping agents 2 and 3:
    # exactly one of each contested type, remaining columns unanimous, >=2 chores.
    for a,b,c in ((1,1,1),(1,3,2),(3,2,1),(3,1,3),(2,3,1),(2,1,3)):
        for j,k in combinations(range(m),2):
            pos = [t for t in range(m) if t != j and t != k]
            for mask in range(1 << (m-2)):
                if mask.bit_count() < 2:
                    continue
                cols = [(b,b,b)]*m
                cols[j],cols[k] = (c,c,-1),(c,-1,c)
                for h,t in enumerate(pos):
                    if mask >> h & 1:
                        cols[t] = (-a,-a,-a)
                submit(cols,'ordered-family')

    # Unrestricted magnitudes, with two guaranteed unanimous chores and two
    # guaranteed contested goods (exactly two positive agents on each).
    for trial in range(6000):
        signs = [(-1,-1,-1)]*2
        for j in range(m-2):
            if j < 2 or rng.randrange(5)==0:
                neg = rng.randrange(3)
                signs.append(tuple(-1 if i==neg else 1 for i in range(3)))
            else:
                signs.append((rng.choice((-1,1)),)*3)
        rng.shuffle(signs)
        cols = []
        for ss in signs:
            common = rng.randrange(1,4)
            cols.append(tuple(x*(common if trial%3==0 else rng.randrange(1,4)) for x in ss))
        submit(cols,'sample')

    for group, st in stats.items():
        print("m",m,group,"[tested, any_kill, screen_pass, zero, min_robust]",st)
        for label in ('count','fraction'):
            s,f,rob,q4,rows,counts = best[group,label]
            layers,parents = direct(list(zip(*rows)),q4)
            assert layers[-2] == f and parents == s
            print(label,"surviving/fair",s,f,"robust",rob,"q4",q4,"all8",counts,
                  "rows",rows,"direct_layer_sizes",layers,flush=True)
```
