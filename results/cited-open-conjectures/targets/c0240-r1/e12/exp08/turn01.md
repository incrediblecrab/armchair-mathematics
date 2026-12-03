```python
from collections import Counter
from itertools import combinations
from time import monotonic
import networkx as nx

n = 29
G = (1 << n) - 1
Q = 127
cores = [Q] + [Q ^ sum(1 << ((i+j) % 7) for j in (0, 1, 3)) for i in range(7)]
coverage = {a: sum(1 << u for u in range(128) if u & ~a == 0) for a in cores}

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x

def hosts(d):
    return [((d << t) & G) | (d >> (n-t)) for t in range(n)]

def mask(points):
    return sum(1 << x for x in points)

def points(s):
    return [i for i in range(n) if s >> i & 1]

def target(p):
    return 511 | mask(p)

def affine_key(d):
    xs = points(d)
    return min(h for k in range(1, n)
               for h in hosts(mask((k*x) % n for x in xs)))

def solve(p):
    H = hosts(target(p))
    anchored = [h for h in H if Q & ~h == 0]
    traces = sorted({y for h in anchored for y in subsets(h & ~Q)})
    groups = {}
    for j, y in enumerate(traces):
        for a in cores:
            x = y | a
            m = sum(1 << t for t, h in enumerate(H) if x & ~h == 0)
            assert m
            groups.setdefault(m, []).append((j, a))
    graph = nx.Graph()
    graph.add_nodes_from(groups)
    graph.add_edges_from((m, k) for m, k in combinations(groups, 2) if m & k)

    best = noncommon = count = mixed_count = 0
    for clique in nx.find_cliques(graph):
        count += 1
        covered = [0] * len(traces)
        shared = G
        for m in clique:
            shared &= m
            for j, a in groups[m]:
                covered[j] |= coverage[a]
        score = sum(c.bit_count() for c in covered)
        best = max(best, score)
        if not shared:
            mixed_count += 1
            noncommon = max(noncommon, score)
        if score > 2048:
            blocks = {traces[j] | a for m in clique for j, a in groups[m]}
            assert Q in blocks
            maximal = sorted(x for x in blocks if not any(x != z and x & ~z == 0 for z in blocks))
            closure = {u for x in maximal for u in subsets(x)}
            assert len(closure) == score
            shifts = [[next(t for t, h in enumerate(H) if (x | z) & ~h == 0)
                       for z in maximal[:i+1]] for i, x in enumerate(maximal)]
            print("WIN", p, "B", points(G ^ target(p)), "score", score,
                  "maximal omissions", [points(x) for x in maximal],
                  "witness shift rows (including diagonal)", shifts, flush=True)
            return None
    assert best >= 2048
    return (len(anchored), len(traces), len(traces)*len(cores), len(groups),
            count, mixed_count, best, noncommon)

intervals = set(hosts((1 << 11)-1))
first = (10, 11)
pairs = [first] + [p for p in combinations(range(9, 29), 2)
                   if p != first and target(p) not in intervals]
keys = {p: affine_key(target(p)) for p in pairs}
reps = {}
for p in pairs:
    reps.setdefault(keys[p], p)
order = list(reps.values()) + [p for p in pairs if reps[keys[p]] != p]
print("noninterval targets", len(order), "affine classes", len(reps), flush=True)
print("row fields: anchor hosts, traces, blocks, masks, maximal cliques, "
      "cliques without common host, optimum, best without common host (0 if absent)")
start = monotonic()
rows = {}
for p in order:
    r = solve(p)
    if r is None:
        break
    rows[p] = r
    if p == first:
        print("first", p, r, flush=True)
    if monotonic()-start > 240:
        print("time checkpoint; next index", len(rows), flush=True)
        break

for label, selected in (("affine representatives", list(reps.values())), ("all orientations", order)):
    data = [(p, rows[p]) for p in selected if p in rows]
    if data:
        peak = max(r[-1] for p, r in data)
        print(label, "finished", len(data), "/", len(selected),
              "optimum histogram", sorted(Counter(r[-2] for p, r in data).items()),
              "noncommon histogram", sorted(Counter(r[-1] for p, r in data).items()),
              "maximal cliques examined", sum(r[4] for p, r in data),
              "noncommon peak example", next((p,r) for p,r in data if r[-1] == peak))
```
