```python
from itertools import chain, combinations, combinations_with_replacement, groupby, product
from functools import cache
from collections import Counter
from math import prod
import numpy as np

P = 998244353

def weights(q):
    den = [(1 - pow(q, j, P)) % P for j in range(1, 21)]
    assert all(den)
    return [0] + [pow(x, -1, P) for x in den]

w, w2 = weights(3), weights(243)

def partitions(n, lo, hi):
    if n == 0:
        yield ()
    for s in range(lo, min(n, hi) + 1):
        for rest in partitions(n - s, s, hi):
            yield (s,) + rest

kids, size, bysize, lookup = [], [], [[] for _ in range(11)], {}

def forests(n, cap):
    for part in partitions(n, 1, cap):
        pools = [combinations_with_replacement(bysize[s], len(tuple(g)))
                 for s, g in groupby(part)]
        for blocks in product(*pools):
            yield tuple(chain.from_iterable(blocks))

for s in range(1, 11):
    for f in forests(s - 1, s - 1):
        a = len(kids)
        lookup[f] = a
        bysize[s].append(a)
        kids.append(f)
        size.append(s)
assert list(map(len, bysize[1:])) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719]

# Message S-B(z). Doubling the mass of one vertex multiplies each
# coloring's weight by the weight of the leaf forced to copy that vertex.
def message(factors, W, mass=1):
    g = [1]
    for f in factors:
        h = [0] * (len(g) + len(f) - 1)
        for i, x in enumerate(g):
            for j, y in enumerate(f):
                h[i + j] += x * y
        g = [v % P for v in h]
    S = sum(x * W[i + mass] for i, x in enumerate(g)) % P
    return (S,) + (0,) * (mass - 1) + tuple(-x % P for x in g)

plain, marked, kernels = [], [], []
for a, f in enumerate(kids):
    if size[a] == 10:
        break
    fs = [plain[t] for t in f]
    plain.append(message(fs, w))
    sites = [(lookup[(0,) + f], message(fs, w, 2))]
    for i, t in enumerate(f):
        if i and f[i - 1] == t:
            continue
        rest = f[:i] + f[i + 1:]
        for grown, forced in marked[t]:
            new = lookup[tuple(sorted(rest + (grown,)))]
            sites.append((new, message(fs[:i] + [forced] + fs[i + 1:], w)))
    marked.append(sites)
    # If R is the product of the other centroid-branch messages, the
    # forbidden contribution is L(z R(z) forced(z)).
    kernels.append([(new, tuple(sum(x * w[1 + r + j] for j, x in enumerate(forced)) % P
                                for r in range(19 - size[a])))
                    for new, forced in sites])

def pack(xs, bits):
    acc = 0
    for x in xs:
        acc = (acc << bits) | x
    return acc

# Carry-free integer convolution: k branch factors have coefficient
# 1-norm < p^k * 2^18; each digit of a final linear functional is < p.
@cache
def tables(k):
    b = 30 * (k + 1) + 20
    return (b, (1 << b) - 1, tuple(pack(reversed(f), b) for f in plain),
            pack(w[1:20], b), pack(w[2:21], b))

@cache
def packed_sites(a, k):
    return [(new, pack(v, tables(k)[0])) for new, v in kernels[a]]

values = {}
parents = extensions = 0
for f in forests(18, 9):
    # Every order-19 tree has one centroid. Its branch multiset is f.
    parents += 1
    k = len(f)
    b, mask, factors, ordinary, doubled = tables(k)
    full = prod(factors[t] for t in f)
    parent_S = (((full * ordinary) >> (18 * b)) & mask) % P
    unrestricted = parent_S * w[1] % P

    extensions += 1
    key = (0,) + f
    if key not in values:
        forbidden = ((full * doubled) >> (18 * b)) & mask
        values[key] = (unrestricted - forbidden) % P

    for i, t in enumerate(f):
        if i and f[i - 1] == t:
            continue
        rest = f[:i] + f[i + 1:]
        sites = packed_sites(t, k)
        extensions += len(sites)
        half = lookup[rest] if size[t] == 9 else None
        shift = (18 - size[t]) * b
        outside = None
        for grown, kernel in sites:
            # At size 10 the centroid becomes an edge: use the unordered
            # pair of rooted halves instead of choosing one endpoint.
            key = (tuple(sorted((half, grown))) if half is not None
                   else tuple(sorted(rest + (grown,))))
            if key in values:
                continue
            if outside is None:
                outside = prod(factors[u] for u in rest)
            forbidden = ((outside * kernel) >> shift) & mask
            values[key] = (unrestricted - forbidden) % P

print("parents, orbit extensions, distinct children:", parents, extensions, len(values))
assert parents == 317955 and len(values) == 823065
bicentroid = sum(size[key[0]] == 10 for key in values)
print("one-centroid, two-centroid:", len(values) - bicentroid, bicentroid)

v = np.fromiter(values.values(), dtype=np.uint32, count=len(values))
v.sort()
tied = {int(x): [] for x in v[1:][v[1:] == v[:-1]]}
for key, x in values.items():
    if x in tied:
        tied[x].append(key)
hist = Counter(map(len, tied.values()))
print("q=3 nonsingleton bucket sizes -> counts:", sorted(hist.items()))
print("q=3 distinct residues:", len(values) - sum((n - 1) * c for n, c in hist.items()))

def edges(key):
    E = []
    next_id = 0
    def add(f, parent=None):
        nonlocal next_id
        u = next_id
        next_id += 1
        if parent is not None:
            E.append((parent, u))
        for t in f:
            add(kids[t], u)
        return u
    if size[key[0]] == 10:
        a, b = key
        add(kids[b], add(kids[a]))
    else:
        add(key)
    assert next_id == 20 and len(E) == 19
    return E

def adjacency(E):
    g = [[] for _ in range(20)]
    for u, v in E:
        g[u].append(v)
        g[v].append(u)
    return g

def direct(E, W):
    g = adjacency(E)
    def visit(v, p):
        return message((visit(u, v) for u in g[v] if u != p), W)
    return visit(0, -1)[0]

def numerator(E):
    g = adjacency(E)
    def visit(v, p):
        states = {(1, ()): 1}
        for u in g[v]:
            if u == p:
                continue
            child = visit(u, v)
            nxt = Counter()
            for (r, l), x in states.items():
                for (s, m), y in child.items():
                    nxt[r, tuple(sorted(l + m + (s,)))] += x * y
                    nxt[r + s, tuple(sorted(l + m))] -= x * y
            states = nxt
        return states
    coeff = Counter()
    for (r, l), c in visit(0, -1).items():
        coeff[tuple(sorted(l + (r,)))] += c
    D = [1] + [0] * 190
    for j in range(1, 21):
        for i in range(190, j - 1, -1):
            D[i] -= D[i - j]
    ans = [0] * 191
    for part, c in coeff.items():
        h = D.copy()
        for j in part:
            for i in range(j, 191):
                h[i] += h[i - j]
        for i, x in enumerate(h):
            ans[i] += c * x
    return ans

pairs = survivors = equal = 0
witness_product = 1
example = None
for x in sorted(tied):
    group = []
    for key in tied[x]:
        E = edges(key)
        assert direct(E, w) == x
        group.append((direct(E, w2), E))
    for (y, A), (z, B) in combinations(group, 2):
        pairs += 1
        witness_product = witness_product * (y - z)**2 % P
        if example is None:
            example = (x, y, z, A, B)
        if y != z:
            continue
        survivors += 1
        a, b = numerator(A), numerator(B)
        print("double tie residues and edge lists:", x, y, A, B)
        if a == b:
            equal += 1
            print("COUNTEREXAMPLE, common D20*S coefficients low to high:", a)
        else:
            i = next(i for i in range(191) if a[i] != b[i])
            print("integer separation (degree, coefficients):", i, a[i], b[i])
print("q=3 tied pairs, double ties, exact equalities:", pairs, survivors, equal)
print("product of squared q=243 differences over q=3 ties, mod p:", witness_product)
print("first q=3 tie (shared residue, second residues, edge lists):", example)
```
