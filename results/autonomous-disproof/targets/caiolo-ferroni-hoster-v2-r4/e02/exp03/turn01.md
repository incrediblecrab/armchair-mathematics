```python
from functools import cache
from itertools import permutations
from math import comb
import networkx as nx

def representatives(m):
    dihedral = [tuple((a + s*i) % m for i in range(m))
                for a in range(m) for s in (1, -1)]
    seen = set()
    for p in permutations(range(m)):
        if p in seen:
            continue
        inv = tuple(p.index(i) for i in range(m))
        seen.update(tuple(b[q[i]] for i in a)
                    for q in (p, inv) for a in dihedral for b in dihedral)
        yield p
    assert len(seen) == 1 or len(seen) == __import__("math").factorial(m)

def graph(p):
    m = len(p)
    edges = ([(i, (i+1) % m) for i in range(m)] +
             [(m+i, m+(i+1) % m) for i in range(m)] +
             [(i, m+p[i]) for i in range(m)])
    return nx.Graph(edges), edges

def gamma(G, edges):
    n, r = len(edges), len(edges) - len(G) + 1
    idx = {frozenset(e): i for i, e in enumerate(edges)}
    flows = [0]
    for cycle in nx.cycle_basis(G):
        v = sum(1 << idx[frozenset((cycle[i-1], cycle[i]))]
                for i in range(len(cycle)))
        flows += [f ^ v for f in flows]
    assert len(set(flows)) == len(flows) == 1 << r
    cols = [sum(1 << j for j, f in enumerate(flows) if f & (1 << e))
            for e in range(n)]
    full = (1 << len(flows)) - 1
    width = (n**r).bit_length()

    @cache
    def covers(space):
        # space indexes the flows supported on D. Deleting e excludes flows
        # using e; the union of surviving supports omits exactly the bridges.
        seen, out = set(), []
        for e, col in enumerate(cols):
            removed = space & col
            if removed and removed not in seen:
                seen.add(removed)
                child = space ^ removed
                assert child.bit_count() * 2 == space.bit_count()
                out.append((e, child))  # first edge giving this cover
        return out

    @cache
    def chains(space, previous, last_was_ascent):
        if space == 1:  # only the zero flow
            return 1
        total = 0
        for label, child in covers(space):
            up = label > previous
            if up and (last_was_ascent or child == 1):
                continue
            total += chains(child, label, up) << (width if up else 0)
        return total

    packed = chains(full, n, False)
    g = tuple((packed >> (width*j)) % (1 << width) for j in range((r-1)//2+1))
    assert packed >> (width*len(g)) == 0 and all(c > 0 for c in g)
    chains.cache_clear()
    covers.cache_clear()
    return g

def discriminant(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g, m):
    return tuple(sum(a*comb(m-2*j, k-j) for j, a in enumerate(g)
                     if 0 <= k-j <= m-2*j) for k in range(m+1))

for m in (5, 6, 7):
    results = []
    reps = list(representatives(m))
    nonplanar = mixed = 0
    for p in reps:
        G, edges = graph(p)
        if nx.check_planarity(G)[0]:
            continue
        nonplanar += 1
        adj = sum((p[(i+1) % m]-p[i]) % m in (1, m-1) for i in range(m))
        mixed += int(0 < adj < m)
        if m == 7 and (not 0 < adj < m or len(results) >= 6):
            continue
        g = gamma(G, edges)
        D = discriminant(g)
        results.append((D, p, g))
        print("m", m, "pi", ''.join(map(str,p)), "adj", adj, "gamma", g,
              "disc", D, flush=True)
        if D <= 0:
            print("RECHECK", m, p, "H* ascending", chow(g, m), flush=True)
    lo, hi = min(results), max(results)
    print("SUMMARY", m, "orbits", len(reps), "nonplanar", nonplanar,
          "nonplanar_mixed", mixed, "tested", len(results),
          "min", lo, "max", hi, "H_at_min", chow(lo[2], m), flush=True)
```
