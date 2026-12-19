```python
from itertools import product
from collections import Counter

def canon(w):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in w)

def words(n):
    return [w for w in product(range(4), repeat=n) if w == canon(w)]

W = words(5)
P = [w for w in W if len(set(w)) == 3 and all(w[i-1] != w[i] for i in range(5))]
profiles = [(w, 'F') for w in W] + [(w, t) for w in P for t in ('S', 'W')]
idx = {p: i for i, p in enumerate(profiles)}
assert (len(W), len(P), len(idx)) == (51, 5, 61)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

seeds = [int(h, 16) for h in """
007b044001500000 01fb001001500000 057f800001fc0000 067a006001500000
075a84e001305080 155cccc801926480 157cc80001d80000 15f8080eda002400
15f9111001db0000 15fa808488005080 1ff8023000500000 1ff8028000b43000
1ff8028280003000 1ff8080280002400
""".split()]
F = set()
for k, d in product(range(5), (1, -1)):
    perm = [idx[canon(tuple(w[(k+d*i) % 5] for i in range(5))), t] for w,t in profiles]
    for s in seeds:
        F.add(sum(1 << perm[i] for i in bits(s)))
F = sorted(F)
assert len(F) == 72

outer = (0,1,2,3,4)
left = (0,1,2,6,5)
right = (0,5,6,3,4)
tri = (2,3,6)
N = [set() for _ in range(7)]
for cycle in (outer, left, right, tri):
    for i, v in enumerate(cycle):
        u = cycle[i-1]
        N[v].add(u)
        N[u].add(v)

def mask(colors):
    r = 0
    for c in colors:
        r |= 1 << c
    return r

def options(c, cycle):
    w = tuple(c[v] for v in cycle)
    key = canon(w)
    yield idx[key, 'F'], (15,)*5
    if key in P:
        cyclic = tuple((1 << w[i-1]) | (1 << w[(i+1)%5]) for i in range(5))
        extra = 15 ^ mask(w)
        yield idx[key, 'S'], tuple(m | extra for m in cyclic)
        yield idx[key, 'W'], cyclic

# 15 also represents "already sees three": union and all subsequent
# tests treat this as satisfied, never as evidence of four actual colors.
rule = [[[0]*61 for _ in range(61)] for _ in range(2)]
for c in words(7):
    lm, rm, om = [list(options(c, cycle)) for cycle in (left, right, outer)]
    base = [mask(c[u] for u in ns) for ns in N]
    tm = mask(c[v] for v in tri)
    for guard in (0,1):
        if guard and tm.bit_count() != 3:
            continue
        actual = base[:]
        if guard:
            for v in tri:
                actual[v] |= 15 ^ tm
        for (i, a), (j, b) in product(lm, rm):
            seen = actual[:]
            for cycle, masks in ((left,a), (right,b)):
                for v,m in zip(cycle,masks):
                    seen[v] |= m
            if min(seen[5].bit_count(), seen[6].bit_count()) < 3:
                continue
            for z, req in om:
                if all(seen[v].bit_count() >= 3 or (seen[v] & m) == m
                       for v,m in zip(outer, req)):
                    rule[guard][i][j] |= 1 << z

def union(xs):
    a = 0
    for x in xs:
        a |= x
    return a

finished = (1 << 51) - 1
for guard, r in enumerate(rule):
    rights = [[union(row[j] for j in bits(f)) for row in r] for f in F]
    cases = [(a,b,union(cols[i] for i in bits(a))) for a in F for b,cols in zip(F,rights)]
    misses = [(a,b,h) for a,b,h in cases if not any((h & f) == f for f in F)]
    hist = Counter((h & finished).bit_count() for a,b,h in cases)
    print("guard", guard, "pairs", len(cases), "contain_member", len(cases)-len(misses),
          "distinct_images", len({h for a,b,h in cases}), "finished_count_hist", sorted(hist.items()))
    if misses:
        a,b,h = min(misses, key=lambda e: ((e[2] & finished).bit_count(), e[2].bit_count(), e))
        print("worst missed pair and image (hex)", *(f"{v:016x}" for v in (a,b,h)),
              "distinct_missed_images", len({e[2] for e in misses}))
```
