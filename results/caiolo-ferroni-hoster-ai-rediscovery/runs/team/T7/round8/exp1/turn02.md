```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, prod

V = range(8)
edges = [(u, v) for u, v in combinations(V, 2) if u < 4 or v == u + 1]
assert len(edges) == 25
E = (1 << len(edges)) - 1
adj = [0] * 8
for u, v in edges:
    adj[u] |= 1 << v
    adj[v] |= 1 << u

def connected(s):
    t = s & -s
    while True:
        u = t
        for v in V:
            if t >> v & 1:
                u |= adj[v] & s
        if u == t:
            return u == s
        t = u

inside = [sum(1 << i for i,(u,v) in enumerate(edges) if s >> u & 1 and s >> v & 1)
          for s in range(256)]
conn = [connected(s) for s in range(256)]

@cache
def partitions(s):
    if not s:
        return [()]
    result = []
    b = s
    while b:
        if b & (s & -s) and conn[b]:
            result.extend((b,) + p for p in partitions(s ^ b))
        b = (b - 1) & s
    return result

def vertices(s):
    return ''.join(str(v) for v in V if s >> v & 1)

def degree_type(s):
    return ''.join(str(d) for d in sorted((adj[v] & s).bit_count() for v in V if s >> v & 1))

layers = [[] for _ in range(8)]
cuts = {}
for p in partitions(255):
    f = sum(inside[b] for b in p)
    layers[8 - len(p)].append(f)
    if len(p) == 2 and p[0].bit_count() == 4:
        a, b = p
        shape = tuple(sorted((degree_type(a), degree_type(b))))
        split = min((a & 15).bit_count(), (b & 15).bit_count())
        cuts[f] = (vertices(a) + '|' + vertices(b), split, shape)
assert len(cuts) == 35 and all(len(set(row)) == len(row) for row in layers)
print("R-flats by rank:", list(map(len, layers)))
print("induced graph pair multiplicities:", sorted(Counter(v[2] for v in cuts.values()).items()))

# Include the clique split to distinguish two classes with the same induced graph pair.
by_type = defaultdict(list)
for f, (_, split, shape) in cuts.items():
    by_type[split, shape].append(f)
groups = sorted((sorted(fs, key=lambda f: cuts[f][0]) for fs in by_type.values()),
                key=lambda fs: cuts[fs[0]][0])
caps = tuple(map(len, groups))
assert sorted(caps) == [1,6,6,6,8,8], list(by_type.items())

ending = {}
def prefixes(f, k):
    counts = [1] + [0]*15
    for j in range(1, k):
        for y in layers[j]:
            if y & f == y:
                for m, n in ending[y]:
                    counts[m] += n
    return counts

for j in range(1,5):
    for f in layers[j]:
        ending[f] = [(m | (1 << (j-1)), n) for m,n in enumerate(prefixes(f,j)) if n]

def gamma(flags):
    h = flags.copy()
    for bit in (1,2,4,8,16):
        for m in range(32):
            if bit & m:
                h[m] -= h[m ^ bit]
    g = [0,0,0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[31 ^ s]
    return tuple(g)

old = set(layers[5])
pref = {f: prefixes(f,5) for f in old | set(cuts)}
base = gamma(prefixes(E,5) + [sum(pref[y][i] for y in old) for i in range(16)])
owners = {f: {y for y in old if y & f == y} for f in cuts}
removed = set().union(*owners.values())
assert all(owners.values()) and len(removed) == sum(map(len, owners.values()))
delta = {f: gamma([0]*16 + [pref[f][i] - sum(pref[y][i] for y in owners[f])
                            for i in range(16)]) for f in cuts}

def L(g):
    a,b,c = g
    return 81*a - 9*b + c

def D(g):
    a,b,c = g
    return b*b - 4*a*c

steps = []
print("baseline gamma:", base, "old hyperplanes removed if all switched:", len(removed))
print("cut | smaller clique count | degree types | multiplicity | old owners | delta gamma | delta L")
for fs in groups:
    f = fs[0]
    assert all(delta[y] == delta[f] and len(owners[y]) == len(owners[f]) for y in fs)
    steps.append(delta[f])
    print(*cuts[f], len(fs), len(owners[f]), delta[f], L(delta[f]))

def coefficients(ks):
    return tuple(base[j] + sum(k*d[j] for k,d in zip(ks,steps)) for j in range(3))

# Independent coefficient check: Propositions 4.6 and 4.7 at three exact arguments.
checks = [(old, base), ((old-removed) | set(cuts), coefficients(caps))]
for f in cuts:
    checks.append(((old-owners[f]) | {f}, tuple(a+b for a,b in zip(base,delta[f]))))
for x in (0,1,2):
    weights = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(7)]
    F = {0: 1}
    for r in range(1,6):
        for f in (layers[r] if r < 5 else old | set(cuts)):
            F[f] = -sum(weights[r-j] * sum(F[y] for y in layers[j] if y & f == y)
                        for j in range(r))
    fixed = [sum(F[y] for y in layers[j]) for j in range(5)]
    for hypers, (a,b,c) in checks:
        sums = fixed + [sum(F[y] for y in hypers)]
        ftop = -sum(weights[6-j]*n for j,n in enumerate(sums))
        htop = ftop + sum((-x)**(6-j)*n for j,n in enumerate(sums))
        assert htop == a*(1+x)**5 + b*x*(1+x)**3 + c*x*x*(1+x)
print("independent recurrence verified for", len(checks), "lattices at x=0,1,2")

Drows, Lrows = [], []
distinct = set()
total = labelled = bad = 0
for ks in product(*(range(n+1) for n in caps)):
    g = coefficients(ks)
    distinct.add(g)
    Drows.append((D(g), ks, g))
    Lrows.append((L(g), ks, g))
    bad += D(g) < 0
    total += 1
    labelled += prod(comb(n,k) for n,k in zip(caps,ks))
assert total == 55566 and labelled == 2**35
print("vectors, labelled choices, distinct triples, negative discriminants:", total, labelled, len(distinct), bad)
print("coefficient minima:", tuple(map(min, zip(*distinct))))
for name, row in [('min D',min(Drows)), ('max D',max(Drows)), ('min L',min(Lrows)), ('max L',max(Lrows))]:
    print(name, "(value, count vector, gamma):", row)

# The change in D from a single switch is affine in the starting counts.
for j,step in enumerate(steps):
    changes = []
    for ks in product(*[(0,n-(i==j)) for i,n in enumerate(caps)]):
        g = coefficients(ks)
        changes.append(D(tuple(a+b for a,b in zip(g,step))) - D(g))
    print("single-step D change", cuts[groups[j][0]][0], min(changes), max(changes))
if bad:
    d,ks,g = min(Drows)
    print("counterexample switches:", [cuts[f][0] for fs,k in zip(groups,ks) for f in fs[:k]])
```
