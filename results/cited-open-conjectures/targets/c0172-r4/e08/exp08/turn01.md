```python
import itertools
from fractions import Fraction
import numpy as np

# Boundary order h=0, L=1, p=2, R=3. Each marked triangle gets
# its own fresh vertex adjacent to its three corners.
families = {
    "HP": [(0, 1, 2), (0, 2, 3)],
    "LR": [(0, 1, 3), (1, 2, 3)],
    "W":  [(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4)],
}
def graph(f, marks):
    faces = families[f]
    n = 1 + max(map(max, faces))
    adj = [set() for _ in range(n)]
    for j, t in enumerate(faces):
        for u, v in itertools.combinations(t, 2):
            adj[u].add(v)
            adj[v].add(u)
        if marks >> j & 1:
            w = len(adj)
            adj.append(set(t))
            for u in t:
                adj[u].add(w)
    return adj

def pinned(adj):
    n = len(adj)
    z = np.arange(4**(n-1), dtype=np.int64)
    c = [np.zeros(len(z), dtype=np.uint8)] + [
        ((z >> (2*i)) & 3).astype(np.uint8) for i in range(n-1)]
    bits = [np.left_shift(np.uint8(1), col) for col in c]
    seen = [np.bitwise_or.reduce([bits[u] for u in a], axis=0) for a in adj]
    return c, seen

pc = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
classes = [1, 3, 5, 9, 15]  # 15 also represents any already-sufficient mask
hubterms = [(15, 1), (3, -3), (6, -3), (1, 2), (2, 6)]
def sector(f, marks):
    adj = graph(f, marks)
    c, seen = pinned(adj)
    ok = np.ones(len(c[0]), dtype=bool)
    for u in set(range(len(adj))) - {0, 1, 3}:
        ok &= pc[seen[u]] >= min(3, len(adj[u]))
    def side(u):
        return np.where(pc[seen[u]] >= 3, 15, seen[u]).astype(np.int64)
    key = (((c[1].astype(np.int64)*16 + side(1))*4 + c[3])*16 + side(3))*16 + seen[0]
    keys, counts = np.unique(key[ok], return_counts=True)
    records = []
    for k, count in zip(keys.tolist(), counts.tolist()):
        k, h = divmod(k, 16)
        k, b = divmod(k, 16)
        k, y = divmod(k, 4)
        x, a = divmod(k, 16)
        records.append((x, a, y, b, h, count))
    mats, lower = [], []
    for flip in range(2):
        T = [np.zeros((20, 20), dtype=object) for _ in hubterms]
        W = np.zeros((12, 12), dtype=np.int64)
        for x, a, y, b, h, count in records:
            if flip:
                x, a, y, b = y, b, x, a
            j = 5*y + classes.index(b)
            for i, prev in enumerate(classes):
                if (prev | a).bit_count() >= 3:
                    for m, (allowed, coef) in enumerate(hubterms):
                        if h & ~allowed == 0:
                            T[m][5*x+i, j] += count
            # A conservative interface for arbitrary mixtures. Incoming state
            # promises {0,d} or an already satisfied vertex. Outgoing promises
            # {0,e} or an already satisfied vertex.
            for d, e in itertools.product(range(1, 4), repeat=2):
                if (1 | (1 << d) | a).bit_count() >= 3 and b & (1 << e):
                    W[3*x+d-1, 3*y+e-1] += count
        mats.append(T)
        lower.append(W)
    return mats, lower, len(adj)

S = {}
W = None
for f, faces in families.items():
    for m in range(1 << len(faces)):
        mats, low, n = sector(f, m)
        S[f, m] = mats, n
        w = np.minimum(low[0], low[1])
        W = w if W is None else np.minimum(W, w)

def count_ring(word):
    total = 0
    for j, (_, coef) in enumerate(hubterms):
        ts = [S[f,m][0][b][j] for f,m,b in word]
        p = ts[0]
        for t in ts[1:]:
            p = p @ t
        total += coef * int(np.trace(p))
    return 4*total

# Independent whole-graph enumeration checks cyclic closure and hub counting.
def whole(word):
    k = len(word)
    adj = [set() for _ in range(k+1)]
    for i, (f,m,b) in enumerate(word):
        g = graph(f,m)
        ids = {0:0, (3 if b else 1):1+i, (1 if b else 3):1+(i+1)%k}
        for v in range(len(g)):
            if v not in ids:
                ids[v] = len(adj)
                adj.append(set())
        for v, nbr in enumerate(g):
            adj[ids[v]].update(ids[u] for u in nbr)
    c, seen = pinned(adj)
    ok = np.ones(len(c[0]), dtype=bool)
    for v in range(len(adj)):
        ok &= pc[seen[v]] >= min(len(adj[v]), 3)
    return 4*int(ok.sum())

check = [('HP',1,0), ('LR',0,1), ('W',0,1)]
assert whole(check) == count_ring(check)
print("independent three-sector check:", count_ring(check))

# Every reflected/unreflected word of length 5 and 7 for every base marking.
# Rotation is just a trace identity; no assumption of reflection symmetry.
for k in (5, 7):
    necklaces = {min(s[t:]+s[:t] for t in range(k))
                 for s in itertools.product(range(2), repeat=k)}
    for f in families:
        rows = []
        changed = 0
        for ff,m in S:
            if f != ff:
                continue
            values = set()
            for s in sorted(necklaces):
                n = 1 + k*(S[f,m][1]-2)
                v = count_ring([(f,m,b) for b in s])
                assert 0 <= v <= 4**n
                values.add(v)
                rows.append((v, m, ''.join(map(str,s)), n))
            changed += len(values) > 1
        print("family,k,rotation-reps,zeros,reflection-sensitive-markings:",
              f,k,len(rows),sum(v==0 for v,*_ in rows),changed)
        print("  (count,markmask,flipword,order) min, max, lowest density:",
              min(rows), max(rows), min(rows,key=lambda a: Fraction(a[0],4**a[3])))

# A closed walk through the entrywise minimum W works for EVERY sector
# choice at every position. Three different spoke colors suffice at the hub.
# Do not sum walks: their sufficient conditions can overlap.
def common_walk(k, start=3):
    states = {(start, 1 << (start//3)): ([start], 1)}
    for _ in range(k):
        nxt = {}
        for (u,mask),(path,lb) in states.items():
            for v in np.flatnonzero(W[u]).tolist():
                key = (v, mask | (1 << (v//3)))
                val = lb*int(W[u,v])
                if key not in nxt or val > nxt[key][1]:
                    nxt[key] = (path+[v], val)
        states = nxt
    return max((p for (u,m),p in states.items() if u==start and m.bit_count()>=3),
               key=lambda p:p[1], default=None)

print("common positive transitions:", int(np.count_nonzero(W)))
for k in (3,4,5,7):
    p = common_walk(k)
    print("universal length",k,"(spoke color, promised nonzero color) and labeled lower bound:",
          ([(s//3, 1+s%3) for s in p[0]], 4*p[1]) if p else None)
```
