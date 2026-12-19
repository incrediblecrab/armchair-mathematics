```python
from itertools import combinations, islice
from collections import Counter
from pysat.solvers import Minisat22

def edge(u, v):
    return min(u, v), max(u, v)

def seed(labels):
    p, e = labels[:7], labels[7:]
    t = {edge(u, v): -1 for u, v in combinations(labels, 2)}
    for u, v in list(zip(p, p[1:])) + list(zip(p[:5], e)) + [(p[6], x) for x in e]:
        t[edge(u, v)] = 0
    for bit, (u, v) in enumerate(combinations(e, 2)):
        t[edge(u, v)] = bit + 1
    return t

def graph(n, table, positive):
    a = [0] * n
    for (u, v), tag in table.items():
        if tag == 0 or tag in positive:
            a[u] |= 1 << v
            a[v] |= 1 << u
    return a

def paths8(a):
    def grow(path, room):
        v = path[-1]
        if len(path) == 8:
            if path[0] < v:
                yield path
            return
        choices = room & a[v]
        future = room & ~((1 << v) | a[v])
        while choices:
            b = choices & -choices
            choices ^= b
            yield from grow(path + (b.bit_length()-1,), future)
    for v in range(len(a)):
        yield from grow((v,), ((1 << len(a))-1) ^ (1 << v))

def subset_count(a, k):
    total = 0
    for vs in combinations(range(len(a)), k):
        s = sum(1 << v for v in vs)
        ds = [(a[v] & s).bit_count() for v in vs]
        if ds.count(1) != 2 or ds.count(2) != k-2:
            continue
        seen = front = 1 << vs[0]
        while front:
            b = front & -front
            new = a[b.bit_length()-1] & s & ~seen
            front = (front ^ b) | new
            seen |= new
        total += seen == s
    return total

old = seed(tuple(range(12)))
pos = lambda m: {i+1 for i in range(10) if m & (1 << i)}
live = [m for m in range(1024) if next(paths8(graph(12, old, pos(m))), None) is None]
assert len(live) == 244
loops = {}
for reuse in (True, False):
    exits = (0, 12, 13, 14, 15) if reuse else (12, 13, 14, 15, 16)
    n = max(exits)+1
    new = seed(tuple(range(1, 8)) + exits)
    assert all(old[p] == new[p] for p in old.keys() & new.keys())
    table = old | new  # Tags 1..10 impose equality of the old and new masks.
    cross = [p for p in combinations(range(n), 2) if p not in table]
    assert len(cross) == (16 if reuse else 25)
    table.update({p: 11+i for i, p in enumerate(cross)})
    allcross = set(range(11, 11+len(cross)))
    loops[reuse] = set()
    dense = set()
    cuts = 0
    with Minisat22() as sat:
        q = max(allcross)
        sat.add_clause([q, -q])
        for m in live:
            bits = pos(m)
            assumptions = [v if v in bits else -v for v in range(1, 11)]
            model = bits | allcross
            while True:
                a = graph(n, table, model)
                paths = list(islice(paths8(a), 64))
                if not paths:
                    loops[reuse].add(m)
                    if allcross <= model:
                        dense.add(m)
                    if m == 0:
                        print("mask-0 loop: reuse", reuse, "cross edges",
                              [p for p in cross if table[p] in model],
                              "edge count", sum(x.bit_count() for x in a)//2,
                              "induced P7/P8 by subsets", (subset_count(a, 7), subset_count(a, 8)),
                              flush=True)
                    break
                for path in paths:
                    clause = set()
                    for i, j in combinations(range(8), 2):
                        v = table[edge(path[i], path[j])]
                        if v > 0:
                            clause.add(-v if j == i+1 else v)
                    assert all((abs(x) in model) == (x < 0) for x in clause)
                    sat.add_clause(sorted(clause))
                    cuts += 1
                if not sat.solve(assumptions=assumptions):
                    break
                model = {v for v in sat.get_model() if v > 0}
    missing = set(live) - loops[reuse]
    print("reuse", reuse, "self-loops", len(loops[reuse]), "all-cross-complete self-loops",
          len(dense), "path cuts", cuts, "missing-mask bitset", hex(sum(1 << m for m in missing)),
          flush=True)
print("self-loop census (reuse, fresh):",
      sorted(Counter((m in loops[True], m in loops[False]) for m in live).items()))
```
