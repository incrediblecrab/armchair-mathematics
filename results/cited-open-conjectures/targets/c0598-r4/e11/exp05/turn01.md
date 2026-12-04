```python
import itertools as it
import tempfile
from pathlib import Path
from collections import Counter
import numpy as np

def bit(v):
    return 1 << (v - 1)

def mask(vs):
    return sum(bit(v) for v in vs)

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b

def pairing(p, q):
    dual = ((p & 21) << 1) | ((p & 42) >> 1)
    return (dual & q).bit_count() & 1

V = list(range(1, 64))
ALL = mask(V)
N = [0] + [mask(q for q in V if pairing(p, q)) for p in V]

def paths(first, last, used, available, length):
    if length == 6:
        if first < last:
            yield used
        return
    for q in vertices(N[last] & available):
        yield from paths(first, q, used | bit(q),
                         available & ~N[last] & ~bit(q), length + 1)

P = np.fromiter((p for v in V for p in paths(v, v, bit(v), ALL ^ bit(v), 1)),
                dtype=np.uint64)
assert len(P) == len(np.unique(P)) == 725760
work = Path(tempfile.mkdtemp(prefix="symp6-"))
np.save(work / "paths.npy", P)
print("table:", len(P), "distinct unordered induced P6s; directory:", work)

def residuals(root, universe):
    keep = P[(P & np.uint64(ALL ^ universe)) == 0]
    return np.unique(keep & np.uint64(ALL ^ root))

cycle = [1, 2 ^ 8, 4, 8, 1 ^ 4, 2 ^ 16]
z, gateway = 16, 4 ^ 32
A = {9, 18, 36, 21, 42}
def cm(p):
    return sum(pairing(p, v) << i for i, v in enumerate(cycle))
assert all(pairing(cycle[i], cycle[j]) == ((i-j) % 6 in (1, 5))
           for i in range(6) for j in range(6))
assert [q for q in V if cm(q) == 0] == [z]
assert cm(gateway) == 42 and pairing(gateway, z)

base = mask(cycle + [z, gateway])
F = residuals(base, ALL)
assert F[0] != 0
singles = {int(m).bit_length() for m in F if int(m).bit_count() == 1}
eligible = ALL ^ mask(singles)
F = residuals(base, eligible)
Fset = set(map(int, F))
others = list(vertices(eligible & N[z] & ~base))
mixed = []
for p, q in it.combinations(others, 2):
    types = {42, cm(p), cm(q)}
    if len(types) == 3 and types - A and bit(p) | bit(q) not in Fset:
        mixed.append((p, q))
print("cycle root:", cycle + [z, gateway], "eligible including root:", eligible.bit_count(),
      "additional individual gateway vectors by cycle mask:", sorted(Counter(map(cm, others)).items()))
print("minimal three-distinct mixed extensions:", len(mixed),
      "distinct unordered pairs of additional masks:", len({tuple(sorted((cm(p), cm(q)))) for p,q in mixed}),
      "examples:", mixed[:5])
np.savez(work / "cycle.npz", base=np.uint64(base), eligible=np.uint64(eligible),
         mixed=np.asarray(mixed, dtype=np.int16).reshape(-1, 2))

v, x, y = 16, 32, 33
core = [u + 16*t for t in (0, 1) for u in range(1, 16)]
X = [p for p in core if pairing(p,x) and not pairing(p,y)]
Y = [p for p in core if pairing(p,y) and not pairing(p,x)]
neutral = [p for p in core if not pairing(p,x) and not pairing(p,y)]
E = X + Y
assert len(X) == len(Y) == 8 and len(neutral) == 7
subsets = {}
for i, j in [(5,2), (4,3)]:
    subsets[i,j] = [(sum(1<<k for k in c+d), tuple(E[k] for k in c+d))
                    for c in it.combinations(range(8),i)
                    for d in it.combinations(range(8,16),j)]

records = []
stats = Counter()
for r in neutral:
    base2 = mask([v,x,y,r])
    F = residuals(base2, base2 | mask(E))
    bad = np.zeros(65536, dtype=bool)
    ids = {w:k for k,w in enumerate(E)}
    for f in F:
        bad[sum(1<<ids[w] for w in vertices(int(f)))] = True
    for k in range(16):
        view = bad.reshape(-1, 2, 1<<k)
        view[:,1,:] |= view[:,0,:]
    for shape, choices in subsets.items():
        for code, ws in choices:
            stats[shape,"all"] += 1
            if bad[code]:
                continue
            stats[shape,"P6free"] += 1
            if not (any(pairing(r,w) for w in ws[:shape[0]]) and
                    any(pairing(r,w) for w in ws[shape[0]:])):
                continue
            stats[shape,"both_touch"] += 1
            h = mask((r,)+ws)
            seen = bit(r)
            while True:
                more = seen
                for w in vertices(seen):
                    more |= N[w] & h
                if more == seen:
                    break
                seen = more
            if seen == h:
                stats[shape,"root_core_connected"] += 1
            records.append((shape[0],r,code,int(seen == h)))
print("split X,Y,neutrals:", X,Y,neutral)
for shape in subsets:
    print("split", shape, {k:stats[shape,k] for k in
                           ["all","P6free","both_touch","root_core_connected"]})
print("split records include disconnected seeds (extensions can connect them); first:", records[:3])
np.save(work / "split.npy", np.array(records, dtype=np.int32).reshape(-1,4))
```
