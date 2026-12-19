```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
from math import comb, factorial, prod
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def width(points):
    v = np.asarray(points, dtype=np.int16)
    if not len(v):
        return 0
    strict = ((v[:, None] & v[None, :]) == v[:, None]) & (v[:, None] != v[None, :])
    match = maximum_bipartite_matching(csr_matrix(strict), perm_type="column")
    return len(v) - int(np.count_nonzero(match >= 0))

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

for title, s, r in [("disjoint", 3, 12), ("overlap", 3, 5)]:
    rows = []
    for t in sorted(submasks(s)):
        rows.append([width([a for a in range(512) if a&s != t and a&r != u])
                     for u in sorted(submasks(r))])
    print(title, "row/col trace masks", sorted(submasks(s)), sorted(submasks(r)), "widths", rows)

layer = tuple(a for a in range(256) if a.bit_count() == 4)
off = [a for a in range(256) if a.bit_count() != 4]
def inc(a,b):
    return (a&b) not in (a,b)
def forced(F):
    return len(F) + width([a for a in range(256) if all(inc(a,b) for b in F)])

w1 = {k:forced(((1<<k)-1,)) for k in range(9) if k != 4}
w2 = {}
for a,b in combinations(off,2):
    if not inc(a,b):
        continue
    key = (*sorted((a.bit_count(),b.bit_count())), (a&b).bit_count())
    if key not in w2:
        w2[key] = forced((a,b))
print("one forced off-rank, widths", w1)
print("two forced off-rank, orbit count/max/width>=66", len(w2), max(w2.values()),
      {k:v for k,v in w2.items() if v>=66})

def orbit_info(edges):
    signatures = []
    for p in permutations(edges):
        signatures.append(tuple(sorted(sum(((a>>j)&1)<<i for i,a in enumerate(p))
                                       for j in range(8))))
    key = min(signatures)
    stab = signatures.count(key) * prod(factorial(n) for n in Counter(key).values())
    return key, factorial(8)//stab

def stats(F):
    mid = [a for a in F if a.bit_count()==4]
    sh = {s for s in layer if len({a&s for a in F}) == 16}
    return (len(sh), sum(a in sh for a in mid), sum((255^a) in sh for a in mid))

reps = {(): ((),1)}
results = defaultdict(list)
for d in range(5):
    if d:
        new = {}
        for old,_ in reps.values():
            for a in layer:
                if a in old:
                    continue
                ext = old+(a,)
                key,n = orbit_info(ext)
                if key not in new:
                    new[key] = (ext,n)
        reps = new
    assert sum(n for _,n in reps.values()) == comb(70,d)
    for holes,n in reps.values():
        F = [a for a in layer if a not in holes]
        results[len(F)].append((stats(F),n,holes))
if max(w2.values()) < 66:
    for k,w in w1.items():
        if w < 66:
            continue
        a = (1<<k)-1
        mids = [b for b in layer if inc(a,b)]
        assert len(mids)+1 == w == 66
        F = [a]+mids
        results[66].append((stats(F),comb(8,k),("off",a)))
for n in sorted(results):
    rr = results[n]
    lo = tuple(min(row[0][i] for row in rr) for i in range(3))
    print("slice size, orbits, labeled, min(h4,anchors0,anchors1)", n, len(rr),
          sum(row[1] for row in rr), lo,
          "min-anchor representatives", [next(row[2] for row in rr if row[0][i]==lo[i]) for i in (1,2)])
```
