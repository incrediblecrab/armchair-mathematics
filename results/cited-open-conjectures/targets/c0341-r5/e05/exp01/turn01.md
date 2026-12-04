```python
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import pickle
import shutil
import tempfile

work = Path(tempfile.mkdtemp(prefix="eight9_"))
print("workspace", work, "C++ compiler", shutil.which("c++"), flush=True)

# A map is a permutation pairing darts; the vertex rotations are the
# consecutive triples (0,1,2), (3,4,5), ... . Include global reflection.
def canon(rot):
    n = 3 * len(rot)
    pos = [None] * n
    for v, row in enumerate(rot):
        for j, d in enumerate(row):
            pos[d] = (v, j)
    best = None
    for sign in (1, -1):
        for root in range(n):
            lab = [-1] * n
            order = []
            def discover(d):
                v, j = pos[d]
                for i in range(3):
                    t = rot[v][(j + sign*i) % 3]
                    lab[t] = len(order)
                    order.append(t)
            discover(root)
            key = []
            for d in order:
                e = d ^ 1
                if lab[e] < 0:
                    discover(e)
                key.append(lab[e])
                if best is not None and key[-1] != best[len(key)-1]:
                    # Compare only when still tied with the best prefix.
                    i = len(key)-1
                    if key[-1] > best[i] and key[:i] == best[:i]:
                        break
            if len(key) == n and (best is None or key < best):
                best = key
    return tuple(best)

def decode(p):
    labels = {}
    for d, e in enumerate(p):
        if d < e:
            a = len(labels)
            labels[d], labels[e] = a, a+1
    return [tuple(labels[d+i] for i in range(3)) for d in range(0,len(p),3)]

def faces(rot):
    succ = {row[j]:row[(j+1)%3] for row in rot for j in range(3)}
    unseen = set(succ)
    out = []
    while unseen:
        d = min(unseen)
        f = []
        while d in unseen:
            unseen.remove(d)
            f.append(d)
            d = succ[d^1]
        assert d == f[0]
        out.append(f)
    return out

def expand(rot, a, b):
    # Split the chosen face by joining two new edge midpoints. If the
    # edge is chosen twice, this inserts a facial digon.
    rows = [list(row) for row in rot]
    n = 3*len(rows)
    def subdivide(d, new):
        for row in rows:
            if d^1 in row:
                row[row.index(d^1)] = new+1
                break
        else:
            raise AssertionError
        rows.append([d^1, new])
    subdivide(a, n)
    if a == b:
        b = n
    subdivide(b, n+2)
    rows[-2].insert(1, n+4)
    rows[-1].insert(1, n+5)
    return rows

levels = {2: [canon([(0,2,4),(1,5,3)])]}
for v in range(4,13,2):
    nxt = set()
    for p in levels[v-2]:
        r = decode(p)
        for f in faces(r):
            for a,b in combinations_with_replacement(f,2):
                nxt.add(canon(expand(r,a,b)))
    levels[v] = sorted(nxt)
    hist = Counter()
    for p in nxt:
        r = decode(p)
        fs = faces(r)
        assert len(fs) == 2+v//2
        where = {d:i for i,f in enumerate(fs) for d in f}
        assert all(where[d] != where[d^1] for d in where)
        hist[min(map(len,fs))] += 1
    print("vertices", v, "maps",len(nxt),"by minimum face length",dict(sorted(hist.items())),flush=True)

with (work/"maps.pkl").open("xb") as f:
    pickle.dump(levels,f)
```

