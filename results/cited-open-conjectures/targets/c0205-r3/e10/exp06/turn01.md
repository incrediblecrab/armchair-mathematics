```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = range(len(E))
F = (1 << len(E)) - 1
def mask(it): return sum(1 << x for x in it)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
L = [mask(j for j in V if j != i and set(E[i]) & set(E[j])) for i in V]
assert len(E) == 18 and all(m.bit_count() == 4 for m in L)
autos = [tuple(E.index(tuple(sorted((p[u], p[v])))) for u,v in E)
         for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
pairs = set(combinations(V,2))
reps = []
while pairs:
    p,q = (9,16) if (9,16) in pairs else min(pairs)
    orb = {tuple(sorted((a[p],a[q]))) for a in autos}
    reps.append((p,q,len(orb)))
    pairs -= orb
print("edge numbering:", E, "automorphisms:", len(autos), "port orbits:", len(reps))

def comp(start, alive):
    seen = 0
    front = start
    while front:
        seen |= front
        new = 0
        for i in bits(front): new |= L[i]
        front = new & alive & ~seen
    return seen

def inspect(p,q):
    C = F ^ (1<<p) ^ (1<<q)
    orig = [C & ~L[i] & ~(1<<i) for i in V]
    sep = [0]*18
    for d in range(4):
        for s in combinations(bits(C),d):
            alive = C ^ mask(s)
            rem = alive
            while rem:
                part = comp(rem & -rem, alive)
                rem ^= part
                for i in bits(part): sep[i] |= alive ^ part
    ok = [a & b for a,b in zip(orig,sep)]
    def count(adj):
        @lru_cache(None)
        def pm(m):
            if not m: return 1
            i = (m & -m).bit_length()-1
            r = m ^ (1<<i)
            return sum(pm(r ^ (1<<j)) for j in bits(adj[i] & r))
        full = pm(C) if not (L[p] >> q & 1) else 0
        partial = 0
        for i,j in combinations(bits(C),2):
            if ((not (L[p] >> i & 1) and not (L[q] >> j & 1)) or
                (not (L[p] >> j & 1) and not (L[q] >> i & 1))):
                partial += pm(C ^ (1<<i) ^ (1<<j))
        return full*256 + partial*128
    return sum(x.bit_count() for x in ok)//2, count(orig), count(ok)

tot = [0,0]
for p,q,w in reps:
    edges,raw,keep = inspect(p,q)
    tot[0] += w*raw
    tot[1] += w*keep
    print((p,q), "multiplicity",w,"eligible nonedges", edges,
          "distinct oriented cores",raw,"after bare-core bypass screen",keep)
print("labeled (port pair,core) totals:", tot)
```
