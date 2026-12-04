```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, gcd
import networkx as nx

N = 21
F = (1 << N) - 1
H = range(0, N, 3)

def mask(xs):
    return sum(1 << x for x in xs)

def points(p):
    return [i for i in range(N) if p >> i & 1]

def rot(p, t):
    return ((p << t) & F) | (p >> (N - t))

@cache
def eligible_key(p):
    phases = tuple(rot(p, h) for h in H)
    return min(phases) if all(p & r for r in phases) else 0

def direct_weights(d):
    witnesses = {0: F}
    for t in range(N):
        a = rot(d, t)
        bit = 1 << t
        x = a
        while x:
            witnesses[x] = witnesses.get(x, 0) | bit
            x = (x - 1) & a
    w = Counter()
    for p, count in Counter(witnesses.values()).items():
        key = eligible_key(p)
        if key:
            w[key] += count
    return w

def graph(w):
    g = nx.Graph()
    ordered = sorted(w, key=lambda p: (p.bit_count(), -w[p], p))
    for p in ordered:
        g.add_node(p, weight=w[p])
    first_class_bound = 0
    for i, p in enumerate(ordered):
        phases = tuple(rot(p, h) for h in H)
        pool = w[p]
        for q in ordered[i + 1:]:
            if all(q & r for r in phases):
                g.add_edge(p, q)
                pool += w[q]
        first_class_bound = max(first_class_bound, pool)
    return g, first_class_bound

def check_construction(d, free_residue, single_residue):
    free = mask(range(free_residue, N, 3))
    generators = [free | (1 << x) for x in range(single_residue, N, 3)]
    holes = set()
    for a in generators:
        x = a
        while x:
            holes.add(x)
            x = (x - 1) & a
    holes.add(0)
    blocks = [rot(d, t) for t in range(N)]
    for x, y in combinations_with_replacement(generators, 2):
        assert any((x | y) & ~a == 0 for a in blocks)
    assert all(rot(x, 3) in holes for x in holes)
    shifts = [next(t for t in H if (generators[0] | y) & ~blocks[t] == 0)
              for y in generators]
    return len(holes), shifts

Q = set(range(7)) - {0, 1, 3}
opp = F ^ mask({3*x for x in Q} | {(1-3*x) % N for x in Q})
w = direct_weights(opp)
_, upper = graph(w)
lower, shifts = check_construction(opp, 2, 0)
assert lower == upper
print("opposite: attained H-optimum, shifts for normalized pairs:", lower, shifts, flush=True)

tie = mask(set(H) | {1, 4, 10})
lower, shifts = check_construction(tie, 0, 1)
print("ten-point explicit construction: D, size, shifts:", points(tie), lower, shifts, flush=True)

units = [a for a in range(N) if gcd(a, N) == 1]
seen = set()
rows = []
profile = {}
for d in range(1 << N):
    if d.bit_count() != 10 or d in seen:
        continue
    xs = points(d)
    orbit = {rot(mask((a*x) % N for x in xs), 0) for a in units}
    orbit = {rot(p, t) for p in orbit for t in range(N)}
    assert d == min(orbit)
    seen.update(orbit)
    w = direct_weights(d)
    g, upper = graph(w)
    clique, value = nx.algorithms.clique.max_weight_clique(g, weight="weight")
    assert sum(w[p] for p in clique) == value <= upper
    assert all(p & rot(q, h) for p, q in combinations_with_replacement(clique, 2) for h in H)
    layers = tuple(sorted(sum(x % 3 == r for x in xs) for r in range(3)))
    rows.append((value, d, len(orbit), sum(w.values())))
    profile.setdefault(layers, Counter())[value] += 1

assert len(seen) == sum(row[2] for row in rows) == comb(21, 10)
levels = sorted({row[0] for row in rows}, reverse=True)
print("labelled / affine classes:", len(seen), len(rows))
for v in levels[:5]:
    group = [row for row in rows if row[0] == v]
    print("H-optimum / affine classes / labelled sets / example D:",
          v, len(group), sum(row[2] for row in group), points(group[0][1]))
print("profile / classes / maximum H-optimum / classes attaining it:")
for layers, counts in sorted(profile.items()):
    print(layers, sum(counts.values()), max(counts), counts[max(counts)])
print("raw eligible pool exceeds 1024 in", sum(raw > 1024 for _, _, _, raw in rows), "classes")
```
