```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

P, Q = 998244353, 3
H = [0] + [pow((1 - pow(Q, j, P)) % P, -1, P) for j in range(1, 80)]

def split(d, m):
    w = 1 << (d - 1)
    return m & ((1 << w) - 1), m >> w

@cache
def canon(d, m):
    if d == 0:
        return m
    a, b = sorted(canon(d - 1, x) for x in split(d, m))
    return a | (b << (1 << (d - 1)))

def signature(d, m):
    tips = [i for i in range(1 << d) if (m >> i) & 1]
    def lca(i, j):
        return d - (i ^ j).bit_length()
    pairs = Counter(lca(i, j) for i, j in combinations(tips, 2))
    triples = Counter()
    for i, j, k in combinations(tips, 3):
        depths = lca(i, j), lca(i, k), lca(j, k)
        triples[min(depths), max(depths)] += 1
    return (len(tips), tuple(pairs[i] for i in range(d)),
            tuple(triples[i, j] for i, j in combinations(range(d), 2)))

# Coefficients of S_T - B_T(z), where B_T(q^c) fixes the root color to c.
def join_mod(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    s = sum(t * H[j] for j, t in enumerate(v, 1)) % P
    return (s,) + tuple(-t % P for t in v)

leaf_mod = (H[1], P - 1)
cherry_mod = join_mod(leaf_mod, leaf_mod)

@cache
def message(d, m):
    if d == 0:
        return cherry_mod if m else leaf_mod
    return join_mod(*(message(d - 1, x) for x in split(d, m)))

# Independent integer coefficient check through q^K. Pack coefficients in
# radix 2^W; even unrestricted colorings at any retained weight fit one digit.
K = 64
W = comb(K + 79 - 1, 79 - 1).bit_length()
cut = (1 << (W * (K + 1))) - 1
digit = (1 << W) - 1

def pack_rows(rows):
    s = sum(rows)
    assert s <= cut
    return s, tuple(s - r for r in rows)

def join_series(a, b):
    return pack_rows([((x * y) << (W * c)) & cut
                      for c, (x, y) in enumerate(zip(a[1], b[1]))])

leaf_series = pack_rows([1 << (W * c) for c in range(K + 1)])
cherry_series = join_series(leaf_series, leaf_series)

@cache
def series(d, m):
    if d == 0:
        return cherry_series if m else leaf_series
    return join_series(*(series(d - 1, x) for x in split(d, m)))

def first_difference(a, b):
    u = a ^ b
    if not u:
        return None
    j = ((u & -u).bit_length() - 1) // W
    return j, (a >> (j * W)) & digit, (b >> (j * W)) & digit

# Every entry is one automorphism orbit, with its number of labeled masks.
orbits = {0: 1, 1: 1}
for d in range(1, 6):
    nxt = {}
    for a, b in combinations_with_replacement(sorted(orbits), 2):
        if a.bit_count() + b.bit_count() <= 8:
            m = a | (b << (1 << (d - 1)))
            nxt[m] = orbits[a] * orbits[b] * (1 if a == b else 2)
    orbits = nxt
    if d < 4:
        continue
    masks = sorted(m for m in orbits if m.bit_count() == 8)
    mass = sum(orbits[m] for m in masks)
    assert mass == comb(1 << d, 8)
    groups = defaultdict(list)
    residues = {}
    for m in masks:
        groups[signature(d, m)].append(m)
        residues[m] = message(d, m)[0]

    candidates = [pair for g in groups.values() for pair in combinations(g, 2)]
    product = 1
    spectrum = Counter()
    modular_ties, series_ties, witnesses = [], [], []
    for a, b in candidates:
        delta = (residues[a] - residues[b]) % P
        product = product * delta % P
        if not delta:
            modular_ties.append((hex(a), hex(b)))
        diff = first_difference(series(d, a)[0], series(d, b)[0])
        if diff is None:
            series_ties.append((hex(a), hex(b)))
        else:
            j, ca, cb = diff
            spectrum[j] += 1
            witnesses.append((j, hex(a), hex(b), ca, cb))

    print("depth, order, labeled masks, marking orbits:", d, (2 << d) + 15, mass, len(masks))
    print("signature groups:", len(groups), "group size -> count:", sorted(Counter(map(len, groups.values())).items()))
    print("within-group pairs:", len(candidates), "distinct residues across ALL orbits:", len(set(residues.values())))
    print("within-group product (smaller numeric mask minus larger) mod", P, "at q =", Q, ":", product)
    print("modular ties:", modular_ties, "integer series ties through", K, ":", series_ties)
    print("first differing q-degree -> number of pairs:", sorted(spectrum.items()))
    if witnesses:
        print("latest separation (degree, masks, integer coefficients):", max(witnesses))
    if d == 4:
        a, b = (canon(d, m) for m in (0x5533, 0x5353))  # SS|DD and SD|SD
        assert a != b and signature(d, a) == signature(d, b)
        diff = first_difference(series(d, a)[0], series(d, b)[0])
        assert diff[0] == 23 and diff[1] - diff[2] == 8
        print("seed canonical masks, signature, residues, first difference:",
              hex(a), hex(b), signature(d, a), (residues[a], residues[b]), diff)
```
