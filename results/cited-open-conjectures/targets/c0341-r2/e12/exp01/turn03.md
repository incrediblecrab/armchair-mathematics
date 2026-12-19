```python
import itertools as it
import time
from functools import lru_cache
import numpy as np

roots = [
    ("444445566", "03 04 05 06 07 08 12 14 15 16 17 18 23 24 28 34 38 45 56 67 78",
     (0,1,4,7), (5,6), (2,3,8)),
    ("444455556", "04 05 06 07 08 12 13 15 16 17 18 23 24 25 34 38 45 48 56 67 78",
     (0,1,5,8), (6,7), (2,3,4)),
    ("444555555", "04 05 06 07 08 12 13 16 17 18 23 24 25 26 34 38 45 48 56 67 78",
     (0,1,6,8), (7,), (2,3,4,5)),
]
colors = [sum(1 << x for x in t) for t in it.combinations(range(5), 2)]
D = np.array([[2-(a & b).bit_count() for b in colors] for a in colors], dtype=np.int32)
walk = [np.eye(10, dtype=bool)]
for _ in range(6):
    walk.append(walk[-1] @ (D == 2))
for d in (1,2,3):
    assert np.array_equal(walk[2*d] & walk[7-2*d], (D >= d-1) & (D <= d))

perms = [tuple(colors.index(sum(1 << p[x] for x in range(5) if c >> x & 1))
               for c in colors) for p in it.permutations(range(5))]
orbits, seen = [], set()
for o in it.product(range(10), repeat=4):
    if o not in seen:
        orbits.append(o)
        seen.update(tuple(p[i] for i in o) for p in perms)
assert len(orbits) == 107

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def ones(x):
    while x:
        h = x & -x
        yield h.bit_length()-1
        x ^= h

bad = {k: [w for w in it.product(range(3), repeat=k)
           if any(sum(L) in (3,5) for L in it.product(
               *[(2*d+2,5-2*d) for d in w]))] for k in (3,4,5)}

def side(edges, V, S):
    n = 3**len(edges)
    ix = np.arange(n, dtype=np.int32)
    digit = [[bits(ix // (3**i) % 3 == d) for d in range(3)] for i in range(len(edges))]
    allbits = (1 << n)-1
    @lru_cache(None)
    def matches(word):
        m = allbits
        for i,d in word:
            m &= digit[i][d]
        return m
    vals = np.array(list(it.product(range(10), repeat=len(V))), dtype=np.int32)
    val = {v: vals[:,i] for i,v in enumerate(V)}
    reach = []
    pos = [m[1] | m[2] for m in digit]
    for o in orbits:
        val.update(zip(S,o))
        ix = sum(3**i * D[val[a],val[b]] for i,(a,b) in enumerate(edges))
        arr = np.zeros(n, dtype=bool)
        arr[ix] = True
        b = bits(arr)
        for i,t in enumerate(pos):
            b |= (b & t) >> (3**i)
        reach.append(b)
    return allbits, matches, reach

def run(name, text, S, U, V):
    start = time.monotonic()
    E = [tuple(map(int,e)) for e in text.split()]
    T = [e for e in E if all(v in S for v in e)]
    A = [e for e in E if any(v in U for v in e)]
    B = [e for e in E if any(v in V for v in e)]
    assert len(T) == 4 and len(set(T+A+B)) == len(T+A+B) == 21
    where = {e:(h,i) for h,G in enumerate((T,A,B)) for i,e in enumerate(G)}
    # No artificial diagonal, no completed metrics: forbid the expanded
    # 3- and 5-cycles on the actual root, including every crossing cycle.
    rules = []
    for k in (3,4,5):
        for cyc in it.permutations(range(9),k):
            if cyc[0] != min(cyc) or cyc[1] > cyc[-1]:
                continue
            idx = [where.get(tuple(sorted((cyc[j-1],cyc[j])))) for j in range(k)]
            if None in idx:
                continue
            for w in bad[k]:
                words = [[],[],[]]
                for (h,i),d in zip(idx,w):
                    words[h].append((i,d))
                rules.append(tuple(tuple(sorted(z)) for z in words))

    aa, am, ar = side(A,U,S)
    bb, bm, br = side(B,V,S)
    profile = [sum(((r >> i)&1) << o for o,r in enumerate(ar))
               for i in range(3**len(A))]
    allowed = [[sum(1 << j for j,o in enumerate(orbits)
                    if d <= D[o[S.index(a)],o[S.index(b)]] <= d+1)
                for d in range(3)] for a,b in T]
    @lru_cache(192)
    def covered(m):
        u = 0
        for o in ones(m):
            u |= br[o]
        return u

    counts = [0,0,0,0]
    for sd in it.product(range(3),repeat=len(T)):
        left, right = aa, bb
        cross = {}
        for tw,aw,bw in rules:
            if any(sd[i] != d for i,d in tw):
                continue
            if not bw:
                left &= ~am(aw)
            elif not aw:
                right &= ~bm(bw)
            else:
                cross[bw] = cross.get(bw,0) | am(aw)
        if not left or not right:
            continue
        Q = (1 << len(orbits))-1
        for i,d in enumerate(sd):
            Q &= allowed[i][d]
        tests = [(trigger & left, bm(bw)) for bw,trigger in cross.items() if trigger & left]
        # At a leaf, every labeling in l imposes the same crossing rules;
        # r consists exactly of the compatible admissible right labelings.
        def visit(j,l,r):
            if not l or not r:
                return
            while j < len(tests):
                tr, ban = tests[j]
                j += 1
                a = l & tr
                if not a or not r & ban:
                    continue
                if a != l:
                    visit(j,l ^ a,r)
                l = a
                r &= ~ban
                if not r:
                    return
            counts[0] += l.bit_count()*r.bit_count()
            counts[1] += 1
            palettes = {profile[i] & Q for i in ones(l)}
            minima = []
            for p in sorted(palettes, key=int.bit_count):
                if any((p & h) == h for h in minima):
                    continue
                minima.append(p)
                counts[2] += 1
                miss = r & ~covered(p)
                if miss:
                    counts[3] += 1
                    if counts[3] == 1:
                        a = next(i for i in ones(l) if profile[i] & Q == p)
                        b = next(ones(miss))
                        labels = dict(zip(T,sd))
                        for private,code in ((A,a),(B,b)):
                            labels.update((e,code//3**i%3) for i,e in enumerate(private))
                        print("first unresolved", name, "".join(str(1+labels[e]) for e in E), flush=True)
        visit(0,left,right)
    print(name, "distinct admissible labelings, rectangles, minimal palette checks, failed checks:",
          *counts, "seconds", round(time.monotonic()-start,2), flush=True)

for root in roots:
    run(*root)
```
