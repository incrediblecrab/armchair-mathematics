```python
import itertools as it
import json
import tempfile
import time
from collections import Counter, defaultdict
import networkx as nx

def cycle_partitions(n, lo=3):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in cycle_partitions(n-k, k):
            yield (k,) + rest

def factor_reps(n, parts):
    # A fixed labelled 2-factor; quotient its complementary matchings by
    # rotations, reflections, and exchanges of consecutive equal cycles.
    cycles, gens, edges = [], [], []
    identity = list(range(n))
    s = 0
    for k in parts:
        c = list(range(s, s+k))
        cycles.append(c)
        edges.extend((c[i], c[(i+1) % k]) for i in range(k))
        for image in (c[1:] + c[:1], c[::-1]):
            g = identity.copy()
            g[s:s+k] = image
            gens.append(g)
        if len(cycles) >= 2 and len(cycles[-2]) == k:
            g = identity.copy()
            g[s-k:s], g[s:s+k] = c, cycles[-2]
            gens.append(g)
        s += k
    def code(a, b):
        return min(a, b)*n + max(a, b)
    forbidden = {code(a,b) for a,b in edges}
    maps = [[code(g[e//n], g[e%n]) for e in range(n*n)] for g in gens]
    def match(rem):
        if not rem:
            yield ()
            return
        a, *tail = rem
        for i,b in enumerate(tail):
            e = code(a,b)
            if e not in forbidden:
                for m in match(tail[:i] + tail[i+1:]):
                    yield (e,) + m
    seen = set()
    for m in match(identity):
        if m in seen:
            continue
        seen.add(m)
        todo = [m]
        while todo:
            u = todo.pop()
            for g in maps:
                v = tuple(sorted(g[e] for e in u))
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        yield edges + [divmod(e,n) for e in m]

def graph_key(g):
    # Only a bucket key: equality is always resolved by exact isomorphism.
    rows = []
    for u in g:
        d = nx.single_source_shortest_path_length(g, u)
        rows.append(tuple(sorted(Counter(
            (min(d[a],d[b]), max(d[a],d[b])) for a,b in g.edges()
        ).items())))
    return tuple(sorted(rows))

start = time.monotonic()
rows = []
for n in range(4,15,2):
    buckets = defaultdict(list)
    factors = 0
    first = len(rows)
    for parts in cycle_partitions(n):
        for edges in factor_reps(n, parts):
            g = nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from(edges)
            if not nx.is_connected(g) or nx.has_bridges(g):
                continue
            factors += 1
            bucket = buckets[graph_key(g)]
            if any(nx.is_isomorphic(g,h) for h in bucket):
                continue
            bucket.append(g)
            # All automorphisms, with no restriction to the generating factor.
            roots = set(range(n))
            for aut in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
                roots.difference_update(v for v in range(n) if aut[v] < v)
            rows.append([n, sorted((min(a,b),max(a,b)) for a,b in edges),
                         sorted(roots)])
    print("order, decorated classes, bases, deletion orbits, seconds:",
          n, factors, len(rows)-first, sum(len(r) for _,_,r in rows[first:]),
          round(time.monotonic()-start,1), flush=True)

# Every connected bridgeless cubic graph has a perfect matching; its
# complement is one of the enumerated 2-factors.
with tempfile.NamedTemporaryFile(mode="w", prefix="threecut_bases_", suffix=".json",
                                 dir=".", delete=False) as f:
    json.dump(rows, f, separators=(",",":"))
    print("Census file:", f.name)
```
