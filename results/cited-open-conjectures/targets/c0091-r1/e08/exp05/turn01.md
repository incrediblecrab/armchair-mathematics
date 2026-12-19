```python
import itertools as it
import math
import pickle
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import networkx as nx

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="k6caps-", dir="."))
orders = list(it.permutations(range(5)))
mixed_ext = (1, 0, 4, 1, 0)
# q[j] is the physical port used toward logical neighbour j.
# Logical neighbours at finite i are infinity, i+1, i+2, i+3, i+4.
mixed_rows = []
for q in orders:
    e = [None] * 5
    for j in range(5):
        e[q[j]] = q[mixed_ext[j]]
    mixed_rows.append(tuple(e))

def canon(seq):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in seq)

groups = defaultdict(list)
for p in it.product(range(4), repeat=5):
    if canon(p) != p:
        continue
    for e in it.product(*(tuple(x for x in range(4) if x != a) for a in p)):
        if canon(p + e) == p + e:
            groups[p].append(e)
rows = [p + e for p, es in groups.items() for e in es]
assert len(rows) == 10376

def row_masks(k, es):
    masks = []
    for j in range(5):
        single = [sum(1 << i for i, e in enumerate(es) if e[j] == x)
                  for x in range(k)]
        masks.append([sum(single[x] for x in range(k) if m >> x & 1)
                      for m in range(1 << k)])
    return (1 << len(es)) - 1, masks

four_specs = [(p, len(es), row_masks(4, es)) for p, es in groups.items()]
mono_spec = row_masks(6, [(1, 2, 3, 4, 5)])
mixed_spec = row_masks(5, mixed_rows)

def compositions(s, n):
    if n == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for tail in compositions(s - i, n - 1):
                yield (i,) + tail

def caps():
    yield 5, tuple((i, (i + 1) % 5) for i in range(5)), tuple(range(5))
    for g in nx.graph_atlas_g():
        m = len(g)
        if m not in (2, 4, 6) or not nx.is_connected(g) or max(dict(g.degree()).values()) > 3:
            continue
        uv = sorted(tuple(sorted(e)) for e in g.edges())
        autos = list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        def transform(edges, a):
            return tuple(sorted((min(a[u], a[v]), max(a[u], a[v])) + rest
                                for u, v, *tail in edges for rest in [tuple(tail)]))
        seen_cores = set()
        for mult in it.product(*(range(1, 5 - max(g.degree(u), g.degree(v))) for u, v in uv)):
            core = [e for e, h in zip(uv, mult) for _ in range(h)]
            rem = [3] * m
            for u, v in core:
                rem[u] -= 1
                rem[v] -= 1
            if any(d not in (0, 2) for d in rem):
                continue
            core = tuple(sorted(core + [(u, u) for u, d in enumerate(rem) if d]))
            if core in seen_cores:
                continue
            images = [transform(core, a) for a in autos]
            seen_cores.update(images)
            stab = [a for a, image in zip(autos, images) if image == core]
            seen = set()
            for lengths in compositions(5, len(core)):
                if any(u == v and h < 2 for (u, v), h in zip(core, lengths)):
                    continue
                if any(core[j] == core[j-1] and
                       (lengths[j] < lengths[j-1] or lengths[j] == 0)
                       for j in range(1, len(core))):
                    continue
                decorated = tuple(e + (h,) for e, h in zip(core, lengths))
                if decorated in seen:
                    continue
                seen.update(transform(decorated, a) for a in stab)
                edges = []
                z = m
                for u, v, h in decorated:
                    path = [u] + list(range(z, z+h)) + [v]
                    edges.extend(zip(path, path[1:]))
                    z += h
                yield z, tuple(edges), tuple(range(m, z))

def plan(n, edges, ports):
    nb = [[] for _ in range(n)]
    for u, v in edges:
        nb[u].append(v)
        nb[v].append(u)
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    assert all(len(nb[u]) == (2 if u in ports else 3) for u in range(n))
    ins = set(ports)
    seq = []
    while len(ins) < n:
        u = max((u for u in range(n) if u not in ins),
                key=lambda u: (sum(w in ins for w in nb[u]),
                               sum(set(nb[w]) <= ins | {u} for w in nb[u]), -u))
        seq.append(u)
        ins.add(u)
    rank = {u: 0 for u in ports}
    rank.update((u, j) for j, u in enumerate(seq, 1))
    steps = [([], [], []) for _ in range(1 + len(seq))]
    for u, v in edges:
        steps[max(rank[u], rank[v])][0].append((u, v))
    for w in range(n):
        step = steps[max(rank[u] for u in nb[w])]
        if w in ports:
            step[2].append((ports.index(w), *nb[w]))
        else:
            step[1].append(tuple(nb[w]))
    return n, ports, seq, steps

def evaluate(pl, k, p, spec):
    n, ports, seq, steps = pl
    full, masks = spec
    c = [-1] * n
    for u, x in zip(ports, p):
        c[u] = x
    found = 0
    palette = (1 << k) - 1
    def visit(t, live):
        nonlocal found
        edges, triples, ends = steps[t]
        for u, v in edges:
            if c[u] == c[v]:
                return
        for u, v, w in triples:
            a, b, d = c[u], c[v], c[w]
            if (a == b == d) or (a != b and a != d and b != d):
                return
        for j, u, v in ends:
            a, b = c[u], c[v]
            allowed = ((1 << a) | (1 << b)) if a != b else palette & ~((1 << p[j]) | (1 << a))
            live &= masks[j][allowed]
        if not (live & ~found):
            return
        if t == len(seq):
            found |= live
            return
        u = seq[t]
        for x in range(k):
            c[u] = x
            visit(t + 1, live)
            if not (live & ~found):
                break
    visit(0, full)
    return found

records = []
stats = defaultdict(Counter)
for n, edges, ports in caps():
    s = stats[n]
    s["all"] += 1
    pl = plan(n, edges, ports)
    mono = evaluate(pl, 6, (0,)*5, mono_spec)
    mixed = evaluate(pl, 5, tuple(range(5)), mixed_spec)
    if not mono and not mixed and n != 5:
        continue
    s["mono_types"] += bool(mono)
    s["mixed_types"] += bool(mixed)
    s["mixed_orders"] += mixed.bit_count()
    s["both"] += bool(mono and mixed)
    table = offset = 0
    for p, size, spec in four_specs:
        table |= evaluate(pl, 4, p, spec) << offset
        offset += size
    assert offset == 10376 and table
    records.append((n, edges, ports, mono, mixed, table))
assert [stats[n]["all"] for n in (5, 7, 9, 11)] == [1, 6, 52, 536]

# Independently exercise the stated 11-vertex seed and its planting.
# Vertex order: s,t,a,b,c,d, followed by the five midpoints.
seed = [(0,2),(0,3),(1,4),(1,5)]
for z, (u,v) in enumerate([(0,2),(1,4),(2,5),(3,5),(3,4)], 6):
    seed.extend([(u,z),(z,v)])
pseed = tuple(range(6,11))
cs = (2,2,1,1,1,1,0,0,0,0,0)
assert all(cs[u] != cs[v] for u,v in seed)
for u in range(11):
    colours = [cs[b if a == u else a] for a,b in seed if u in (a,b)]
    if u in pseed:
        colours.append(1 + pseed.index(u))
    assert len(set(colours)) == 2
assert evaluate(plan(11,seed,pseed), 6, (0,)*5, mono_spec) == 1

with (work/"catalog.pkl").open("xb") as f:
    pickle.dump((rows, orders, records), f, protocol=5)
print("CATALOG", str(work/"catalog.pkl"))
for n in sorted(stats):
    print(n, dict(stats[n]))
for label, idx in [("monochromatic", 3), ("finite mixed", 4)]:
    sizes = [r[5].bit_count() for r in records if r[idx]]
    print(label, "physical four-table sizes", (min(sizes),max(sizes)) if sizes else None)
print("explicit seed planting checked; elapsed", round(time.monotonic()-start,2))
```
