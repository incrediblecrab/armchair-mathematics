```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

def pentagons(G):
    out = set()
    def visit(path):
        if len(path) == 5:
            if G.has_edge(path[-1], path[0]) and path[1] < path[-1]:
                out.add(tuple(path))
            return
        for v in G[path[-1]]:
            if v > path[0] and v not in path:
                visit(path + [v])
    for v in G:
        visit([v])
    return sorted(out)

# A(k=1,t=2) from the stated chord formula, with its designated rim first.
A = nx.cycle_graph(11)
for i in (1, 2):
    for x in (-i, 1-i):
        A.add_edge(x % 11, (x + 3*i + 1) % 11)
rim = [edge(i, (i+1) % 5) for i in range(5)]
inner = sorted(set(edge(*e) for e in A.edges) - set(rim))
edges = rim + inner
cycles = pentagons(A)
H = [sum(1 << edges.index(edge(c[i], c[(i+1) % 5])) for i in range(5))
     for c in cycles]
print("disk pentagons:", cycles, "non-rim edges:", inner)

colors = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
perms = [[colors.index(sum(1 << p[i] for i in range(5) if c >> i & 1))
          for c in colors] for p in permutations(range(5))]
tri_id, triples = {}, []
for t in product(range(10), repeat=3):
    if t not in tri_id:
        j = len(triples)
        triples.append(t)
        for p in perms:
            tri_id[tuple(p[x] for x in t)] = j

# Extend only across the interior: its only boundary contacts are 0,3,4.
# An unrepaired edge needs disjoint pairs. A three-edge path accepts exactly
# unequal pairs, which we also check directly in KG(5,2).
D = [sum(1 << j for j, b in enumerate(colors) if not a & b) for a in colors]
T = [sum(1 << j for j in range(10)
         if any(D[h] >> j & 1 for m in range(10) if D[i] >> m & 1
                for h in range(10) if D[m] >> h & 1)) for i in range(10)]
assert T == [1023 ^ (1 << i) for i in range(10)]

def extension_mask(S):
    adj = [[] for _ in range(11)]
    for j, (u, v) in enumerate(inner):
        ok = T if S >> j & 1 else D
        adj[u].append((v, ok))
        adj[v].append((u, ok))
    def solve(dom, todo):
        if not todo:
            return True
        u = min(todo, key=lambda v: dom[v].bit_count())
        rest = todo - {u}
        opts = dom[u]
        while opts:
            bit = opts & -opts
            opts ^= bit
            a = bit.bit_length()-1
            q = dom.copy()
            for v, ok in adj[u]:
                if v in rest:
                    q[v] &= ok[a]
                    if not q[v]:
                        break
            else:
                if solve(q, rest):
                    return True
        return False
    ans = 0
    for j, t in enumerate(triples):
        dom = [1023]*11
        for u, a in zip((0,3,4), t):
            for v, ok in adj[u]:
                dom[v] &= ok[a]
        if solve(dom, set(range(5, 11))):
            ans |= 1 << j
    return ans

from functools import lru_cache
extension_mask = lru_cache(None)(extension_mask)
safe, families = {}, {}
for R in range(1, 32):
    unmet = [c >> 5 for c in H if not c & R]
    local = [s for s in range(1 << len(inner)) if all(s & c for c in unmet)
             and all(any((s & c) == (1 << j) for c in unmet)
                     for j in range(len(inner)) if s >> j & 1)]
    assert local
    families[R] = local
    safe[R] = (1 << len(triples)) - 1
    for s in local:
        safe[R] &= extension_mask(s)

# For each rim word, test all ten ways the disk can be identified with it.
# Requiring extension under ALL local repairs and identifications is a
# sufficient certificate, not an assumption that all disks are equivalent.
maps = [tuple((a+d*i) % 5 for i in range(5)) for a in range(5) for d in (1,-1)]
ei = {e:i for i,e in enumerate(rim)}
def pull(R, p):
    return sum(((R >> ei[edge(p[i], p[(i+1)%5])]) & 1) << i for i in range(5))

words, seen = [], set()
for t in product(range(10), repeat=5):
    if t in seen or any(t[i] == t[(i+1)%5] for i in range(5)):
        continue
    seen.update(tuple(p[x] for x in t) for p in perms)
    bad = sum(1 << i for i in range(5) if colors[t[i]] & colors[t[(i+1)%5]])
    words.append((bad, [tri_id[t[p[0]], t[p[3]], t[p[4]]] for p in maps]))
print("triple orbits:", len(triples), "proper rim-word orbits:", len(words))
print("R, interior-minima range, allowed rim orbits, universally safe, safe by #overlaps")
for R in range(1,32):
    rs = [pull(R,p) for p in maps]
    if R != min(rs):
        continue
    eligible = [(b, ids) for b,ids in words if not b & ~R]
    good = [b for b,ids in eligible
            if all(safe[r] >> j & 1 for r,j in zip(rs,ids))]
    print(f"{R:05b}", (min(len(families[r]) for r in rs),
                        max(len(families[r]) for r in rs)),
          len(eligible), len(good), sorted(Counter(b.bit_count() for b in good).items()))
print("dodecahedron pentagons incident with 0:",
      [c for c in pentagons(nx.dodecahedral_graph()) if 0 in c])
```
