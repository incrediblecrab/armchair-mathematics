```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

J = tuple(range(5))
D0 = (0, 1)
def comp(d):
    return tuple(i for i in J if i not in d)

W = [w for w in product(range(4), repeat=5)
     if all(w[j] != w[(j+1) % 5] for j in J)]
A = np.array(W)
n = len(W)
def canonical(w):
    names = list(dict.fromkeys(w))
    return tuple(names.index(x) for x in w)
roots = [i for i,w in enumerate(W) if canonical(w) == w]
assert (n, len(roots)) == (240, 10)
assert all(sum(canonical(v) == W[i] for v in W) == 24 for i in roots)

# A mate's colour must differ from the repeated cycle-neighbour colour,
# or be one of the two cycle-neighbour colours when those are distinct.
def endpoint(j, k):
    left, right = A[:, (j-1)%5, None], A[:, (j+1)%5, None]
    mate = A[None, :, k]
    return np.where(left == right, mate != left, (mate == left) | (mate == right))
single = {(j,k): (A[:,j,None] != A[None,:,k]) & endpoint(j,k) & endpoint(k,j).T
          for j in J for k in ((j-1)%5, (j+1)%5)}
def matrix(d, img):
    return np.logical_and.reduce([single[j,k] for j,k in zip(d,img)])
def masks(m):
    return tuple(int.from_bytes(row.tobytes(), 'little')
                 for row in np.packbits(m, axis=1, bitorder='little'))
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

seams, rows, ceilings = {}, {}, {}
for d in sorted({tuple(sorted(p)) for h in (2,3) for p in permutations(J,h)}):
    seams[d] = []
    for img in product(*[[(j-1)%5,(j+1)%5] for j in d]):
        if len(set(img)) != len(d):
            continue
        key = (d,img)
        m = matrix(*key)
        rows[key] = masks(m)
        ceilings[key] = int.from_bytes(np.packbits(m.any(axis=0), bitorder='little').tobytes(), 'little')
        seams[d].append((key,comp(img)))

@lru_cache(maxsize=160000)
def step(key, s):
    out, cap, r = 0, ceilings[key], rows[key]
    for i in bits(s):
        out |= r[i]
        if out == cap:
            break
    return out

d = D0
period = []
for img in [(4,2),(4,0,2),(0,4),(2,3,4)]:
    key = (d,img)
    assert key in rows
    period.append(key)
    d = comp(img)
assert d == D0
for q in (3,4):
    ids = [i for i,w in enumerate(W) if max(w) < q]
    P = np.eye(len(ids), dtype=np.int64)
    for key in period:
        P = P @ matrix(*key)[np.ix_(ids,ids)].astype(np.int64)
    print("specified period, palette", q, "exact labelled colourings", int(np.trace(P)))
    R = np.eye(len(ids), dtype=bool)
    stats = []
    for rep in range(1,9):
        R = R @ (P != 0)
        stats.append(int(np.trace(R.astype(int))))
    print("positive diagonal entries, repetitions 1..8:", stats)
    if np.trace(P):
        i0 = ids[next(i for i,x in enumerate(P.diagonal()) if x)]
        allowed = sum(1<<i for i in ids)
        layers = [1<<i0]
        for key in period:
            layers.append(step(key,layers[-1]) & allowed)
        i = i0
        path = []
        for t in reversed(range(len(period))):
            i = next(h for h in bits(layers[t]) if rows[period[t]][h] & (1<<i))
            path.append(W[i])
        path.reverse()
        adj = { (t,j): { (t,(j-1)%5), (t,(j+1)%5) }
               for t in range(4) for j in J }
        for t,(dom,img) in enumerate(period):
            for j,k in zip(dom,img):
                u,v = (t,j), ((t+1)%4,k)
                adj[u].add(v)
                adj[v].add(u)
        for (t,j), ns in adj.items():
            cs = {path[h][k] for h,k in ns}
            assert len(ns) == 3 and len(cs) == 2 and path[t][j] not in cs
        print("verified witness:", [''.join(map(str,w)) for w in path])

# Up to simultaneous dihedral relabelling, the initial pair is adjacent
# or nonadjacent. Count labelled seam sequences, not isomorphism classes.
for start in [(0,1),(0,2)]:
    for length in (2,4,6):
        hist = Counter()
        common = set(roots)
        first_bad = []
        def visit(d, layer, seq):
            for key, dest in seams[d]:
                if len(seq)+1 == length and dest != start:
                    continue
                nxt = tuple(step(key,s) for s in layer)
                if len(seq)+1 < length:
                    visit(dest,nxt,seq+[key])
                else:
                    good = {i for i,s in zip(roots,nxt) if s & (1<<i)}
                    hist[24*len(good)] += 1
                    common.intersection_update(good)
                    if not good and not first_bad:
                        first_bad.extend(seq+[key])
        visit(start,tuple(1<<i for i in roots),[])
        print("start",start,"length",length,"closed",sum(hist.values()),
              "diagonal histogram",sorted(hist.items()),
              "always-closing roots",[''.join(map(str,W[i])) for i in sorted(common)],
              "first zero",first_bad,flush=True)
```
