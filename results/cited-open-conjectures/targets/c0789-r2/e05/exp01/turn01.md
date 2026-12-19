```python
from collections import Counter
from functools import cache
from itertools import combinations

p, inf = 17, 17
# Each 34-bit lane has 17 low bits for the possible starting points
# of an edge. The spare 17 bits permit cyclic shifts without carry.
low = sum(((1 << 17) - 1) << (34 * j) for j in range(9))

def arc(a, b):
    if a == inf or b == inf:
        return 1 << (34 * 8 + (b if a == inf else a)), a == inf
    d = (b - a) % p
    if d <= 8:
        return 1 << (34 * (d - 1) + a), True
    return 1 << (34 * (p - d - 1) + b), False

@cache
def triangle(t):
    edges = positive = 0
    for a, b in zip(t, t[1:] + t[:1]):
        bit, forward = arc(a, b)
        edges |= bit
        if forward:
            positive |= bit
    return edges, positive

def shifts(x):
    double = x | (x << 17)
    return tuple((double >> h) & low for h in range(17))

@cache
def branches(rem):
    a = rem[0]
    return tuple(
        ((a, b, c), triangle((a, b, c))[0],
         tuple(x for x in rem[1:] if x != b and x != c))
        for b, c in combinations(rem[1:], 2)
    )

anchor = (inf, 0, 1)
prefix = [0] * 9
seeds = []
path = [anchor]

def enumerate_partitions(rem, edges):
    if rem:
        for t, e, rest in branches(rem):
            path.append(t)
            enumerate_partitions(rest, edges | e)
            path.pop()
        return
    prefix[0] += 1
    double = edges | (edges << 17)
    for h in range(1, 9):  # autocorrelation at -h equals that at h
        if (edges & (double >> h)).bit_count() != 2:
            return
        prefix[h] += 1
    seeds.append((prefix[0] - 1, tuple(path)))

enumerate_partitions(tuple(range(2, 17)), triangle(anchor)[0])
assert prefix[0] == 1401400
print("Gap 1: counts after shifts 1 through h, h=0,...,8:", prefix, flush=True)

supports, oriented = [], []
for d in range(1, 9):
    for rank, seed in seeds:
        ts = tuple(tuple(inf if x == inf else d*x % p for x in t) for t in seed)
        masks = [triangle(t) for t in ts]
        E = sum(e for e, _ in masks)
        assert E.bit_count() == 18
        es = shifts(E)
        common = [E & es[h] for h in range(1, 9)]
        assert all(m.bit_count() == 2 for m in common)
        ids = []
        # Whole-partition inversion lets us fix the infinity triangle.
        # On two common edges the XOR of their disagreement bits must be 1.
        for flips in range(0, 64, 2):
            pos = sum((e ^ pos0) if flips >> j & 1 else pos0
                      for j, (e, pos0) in enumerate(masks))
            ps = shifts(pos)
            if all(((pos ^ ps[h]) & m).bit_count() == 1
                   for h, m in enumerate(common, 1)):
                ids.append(len(oriented))
                oriented.append((len(supports), flips, ps))
        supports.append((d, rank, ts, es, ids))

print("Unsigned orbits per gap:", dict(Counter(v[0] for v in supports)))
print("Gap 1: histogram {orientation solutions modulo inversion: orbits}:",
      dict(sorted(Counter(len(v[4]) for v in supports if v[0] == 1).items())),
      flush=True)

unsigned_adj = [set() for _ in supports]
signed_adj = [set() for _ in oriented]
for i, (d, _, _, es, ids) in enumerate(supports):
    for j in range(i + 1, len(supports)):
        d2, _, _, fs, jds = supports[j]
        if d == d2:
            continue
        E = es[0]
        if not all((E & f).bit_count() == 2 for f in fs):
            continue
        unsigned_adj[i].add(j)
        common = tuple(E & f for f in fs)
        for a in ids:
            pos = oriented[a][2][0]
            for b in jds:
                qs = oriented[b][2]
                if all(((pos ^ q) & m).bit_count() == 1
                       for q, m in zip(qs, common)):
                    signed_adj[a].add(b)

def clique_census(forward):
    counts, best = Counter(), ()
    def visit(chosen, available):
        nonlocal best
        counts[len(chosen)] += 1
        if len(chosen) > len(best):
            best = chosen
        for v in available:
            visit(chosen + (v,), available & forward[v])
    visit((), set(range(len(forward))))
    return dict(sorted(counts.items())), best

uc, ub = clique_census(unsigned_adj)
sc, sb = clique_census(signed_adj)
print("Unsigned clique counts by distinct-gap count:", uc)
print("Orientable clique counts (oriented vertices modulo inversion):", sc)
print("Maximum unsigned / orientable gaps:", len(ub), len(sb))

family = set()
for v in sb:
    i, flips, _ = oriented[v]
    d, rank, ts, _, _ = supports[i]
    cycles = tuple((a, c, b) if flips >> j & 1 else (a, b, c)
                   for j, (a, b, c) in enumerate(ts))
    print("Maximum orientable witness: gap, enumeration rank, directed seed:",
          d, rank, cycles)
    for h in range(p):
        g = [-1] * 18
        for t in cycles:
            a, b, c = (inf if x == inf else (x + h) % p for x in t)
            g[a], g[b], g[c] = b, c, a
        g = tuple(g)
        assert sorted(g) == list(range(18))
        assert all(g[x] != x and g[g[x]] != x and g[g[g[x]]] == x
                   for x in range(18))
        family.update((g, tuple(g.index(x) for x in range(18))))

assert len(family) == 34 * len(sb)
agreement = Counter()
for g, f in combinations(family, 2):
    n = sum(a == b for a, b in zip(g, f))
    inverse = all(f[g[x]] == x for x in range(18))
    assert n == (0 if inverse else 1)
    agreement[n] += 1
print("Independently verified permutations; distinct-pair agreement histogram:",
      len(family), dict(sorted(agreement.items())))
print("Meets Proposition 2.13 at s=17:", len(family) == 272)
```
