```python
from functools import lru_cache
from itertools import product
from collections import defaultdict
import networkx as nx
import numpy as np

# Enumerate triangular disks with prescribed numbers of incident disk
# triangles at the boundary vertices, and k interior vertices of degree >=5.
# Cone the initial pentagon to a deleted degree-5 root. Euler guarantees
# such a root in every parent, irrespective of which vertex is later deleted.
@lru_cache(maxsize=60000)
def canon(d):
    m = len(d)
    return min((tuple(d[i] for i in p), p)
               for a in range(m) if d[a] == min(d)
               for s in (1, -1)
               for p in [tuple((a+s*j) % m for j in range(m))])

def possible(d, k):
    m = len(d)
    spare = k + 3*m - 6 - sum(d)  # sum(degree-5) over interior vertices
    return (min(d) >= 1 and max(d) <= m+k-2 and
            0 <= spare <= k*(m+k-6) and
            not (k and m <= 4) and (k or min(d) == 1))

@lru_cache(maxsize=100000)
def plans(d, k):
    m = len(d)
    if m == 3:
        return ((((0, 1, 2), ()),) if k == 0 and d == (1, 1, 1) else ())
    out = []
    def add(face, *children):
        steps = []
        for ids, ds, ki in children:
            if not possible(ds, ki):
                return
            cd, perm = canon(ds)
            if not plans(cd, ki):
                return
            steps.append((tuple(ids[i] for i in perm), cd, ki))
        out.append((face, tuple(steps)))
    if d[0] == 1:
        add((m-1, 0, 1), (tuple(range(1, m)),
            (d[1]-1,) + d[2:-1] + (d[-1]-1,), k))
    else:
        # Peel the triangle on edge 0--1; its third vertex is new or is j.
        if k:
            spare = k+3*m-6-sum(d)
            for h in range(5, min(5+spare, m+k-1)+1):
                add((0, 1, m), ((0, m) + tuple(range(1, m)),
                    (d[0]-1, h-1, d[1]-1) + d[2:], k-1))
        for j in range(3, m-1):
            for t in range(1, d[j]-1):
                left = (d[1]-1,) + d[2:j] + (t,)
                right = (d[j]-1-t,) + d[j+1:] + (d[0]-1,)
                for kl in range(k+1):
                    add((0, 1, j), (tuple(range(1, j+1)), left, kl),
                        (tuple(range(j, m))+(0,), right, k-kl))
    return tuple(out)

def disks(ids, d, k, nxt):
    m = len(d)
    for face, children in plans(d, k):
        names = ids + (nxt,)
        tri = (tuple(names[i] for i in face),)
        start = nxt + int(m in face)
        branches = []
        for pos, ds, ki in children:
            branches.append(disks(tuple(names[i] for i in pos), ds, ki, start))
            start += ki
        for parts in product(*branches):
            yield tri + sum(parts, ())

def rims(slack, pre=()):
    if len(pre) == 5:
        if canon(pre)[0] == pre:
            yield pre
    else:
        for x in range(slack+1):
            yield from rims(slack-x, pre+(3+x,))

def parents(n):
    buckets = defaultdict(list)
    for d in rims(n-12):
        for faces in disks(tuple(range(5)), d, n-6, 5):
            g = nx.Graph()
            g.add_nodes_from(range(n))
            for a,b,c in faces + tuple((n-1,i,(i+1)%5) for i in range(5)):
                g.add_edges_from(((a,b),(b,c),(c,a)))
            if len(g.edges) != 3*n-6 or min(dict(g.degree()).values()) < 5:
                continue
            key = tuple(sorted(tuple(sorted(g.degree(w) for w in g[v])) for v in g))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]):
                continue
            buckets[key].append(g)
            assert nx.check_planarity(g)[0]
            if nx.node_connectivity(g) == 5:
                yield g

def count(g, deleted):
    vs = sorted(set(g)-{deleted})
    bit = {v:1<<i for i,v in enumerate(vs)}
    L = 1 << (len(vs)-1)  # highest-index survivor fixed to zero
    x = np.arange(L, dtype=np.int64)
    good = np.ones(L, dtype=bool)
    for v in vs:
        mask = sum(bit[w] for w in g[v] if w != deleted)
        assert mask.bit_count() >= 4
        y = x & mask
        good &= (y != 0) & (y != mask)
    b = int(good.sum())
    z = good.astype(np.int64)
    h = 1
    while h < L:
        blocks = z.reshape(-1, 2*h)
        a = blocks[:,:h].copy()
        c = blocks[:,h:].copy()
        blocks[:,:h], blocks[:,h:] = a+c, a-c
        h *= 2
    numerator = int((z*z*z).sum())  # absolute sum <= L^3 <= 2^48
    S, rem = divmod(numerator, L)
    assert rem == 0 and S >= 0 and S % 6 == 0
    if len(g) == 12:
        valid = np.flatnonzero(good)
        assert S == sum(int(good[p ^ valid].sum()) for p in valid)
    return b, S

for n in range(12,19):
    rows = []
    ng = 0
    for g in parents(n):
        ng += 1
        aut = list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        todo = set(g)
        g6 = nx.to_graph6_bytes(g, header=False).decode().strip()
        while todo:
            v = min(todo)
            orb = {a[v] for a in aut}
            todo -= orb
            b,S = count(g,v)
            rows.append((S,g6,v,b,len(orb)))
            if S == 0:
                print("ZERO: parent graph6, deleted vertex, |B|:",g6,v,b,flush=True)
    print("n, parents, orbits, zeros, sumS:",n,ng,len(rows),
          sum(r[0]==0 for r in rows),sum(r[0] for r in rows),
          "min/max (S, parent graph6, deleted, |B|, orbit size):",
          (min(rows),max(rows)) if rows else None,flush=True)
```
