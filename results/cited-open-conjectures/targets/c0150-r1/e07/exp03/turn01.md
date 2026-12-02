```python
from collections import Counter, defaultdict, namedtuple
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

L = ()
A = (L, L)
B = {(a, b): (L,) * a + (A,) * b
     for a, b in product(range(1, 6), range(1, 4))}
bases = list(product(range(7), range(6)))
inventories = [g for k in (1, 2, 3)
               for g in combinations_with_replacement(B, k)]
N, D, P = 67, 6, 998244353
W = N // 2 + D  # A bipartition coloring gives w <= floor(n/2).
assert len(bases) * len(inventories) == 34230

def canonical(tree):
    adj = []
    def build(t, parent):
        v = len(adj)
        adj.append([])
        if parent >= 0:
            adj[v].append(parent)
            adj[parent].append(v)
        for u in t:
            build(u, v)
    build(tree, -1)
    deg = list(map(len, adj))
    front = [v for v, d in enumerate(deg) if d == 1]
    left = len(adj)
    while left > 2:
        left -= len(front)
        nxt = []
        for v in front:
            for u in adj[v]:
                deg[u] -= 1
                if deg[u] == 1:
                    nxt.append(u)
        front = nxt
    def code(v, par):
        return "(" + "".join(sorted(code(u, v) for u in adj[v] if u != par)) + ")"
    if len(front) == 1:
        return (code(front[0], -1),)
    u, v = front
    return tuple(sorted((code(u, v), code(v, u))))

def minrows(t, k):
    cost, mult = list(range(k)), [1] * k
    for u in t:
        a, b = minblocked(u, k)
        for c in range(k):
            cost[c] += a[c]
            mult[c] *= b[c]
    return cost, mult

@cache
def minblocked(t, k):
    cost, mult = minrows(t, k)
    a, b = [], []
    for c in range(k):
        w = min(cost[i] for i in range(k) if i != c)
        a.append(w)
        b.append(sum(mult[i] for i in range(k) if i != c and cost[i] == w))
    return a, b

def optimum(t, k):
    cost, mult = minrows(t, k)
    w = min(cost)
    return w, sum(m for x, m in zip(cost, mult) if x == w)

# Exact stable coefficients through W. Each coefficient fits in one digit:
# even ignoring all edges there are at most binom(N+W-1,W) colorings of a weight.
bits = comb(N + W - 1, W).bit_length()
digit = (1 << bits) - 1
mask = (1 << (bits * (W + 1))) - 1
mon = tuple(1 << (bits * c) for c in range(W + 1))

def packed_forest(children):
    v = (1,) * (W + 1)
    for u in children:
        v = tuple((a * b) & mask for a, b in zip(v, packed_blocked(u)))
    return v

@cache
def packed_blocked(t):
    v = tuple((a * b) & mask for a, b in zip(mon, packed_forest(t)))
    s = sum(v) & mask
    return tuple((s - x) & mask for x in v)

base_children = {(l, s): (L,) * l + (A,) * s for l, s in bases}
packed_bases = {h: tuple((a * b) & mask for a, b in
                         zip(mon, packed_forest(children)))
                for h, children in base_children.items()}

# Independent full stable evaluations. For the polynomial F in the root
# marker z, F(q^c) conditions on color c, and L(z^i) = 1/(1-q^i).
def modular_evaluator(q):
    inv = [0] + [pow((1 - pow(q, i, P)) % P, -1, P) for i in range(1, N + 1)]
    def forest(children):
        v = [1]
        for u in children:
            h = blocked(u)
            out = [0] * (len(v) + len(h) - 1)
            for i, a in enumerate(v):
                for j, b in enumerate(h):
                    out[i + j] += a * b
            v = [x % P for x in out]
        return v
    @cache
    def blocked(t):
        v = forest(t)
        s = sum(a * inv[i + 1] for i, a in enumerate(v)) % P
        return [s] + [(-a) % P for a in v]
    linear = {}
    for h, children in base_children.items():
        v = forest(children)
        linear[h] = [sum(a * inv[i + j + 1] for i, a in enumerate(v)) % P
                     for j in range(46)]
    @cache
    def gadgets(g):
        return forest(tuple(B[x] for x in g))
    def evaluate(h, g):
        return sum(a * b for a, b in zip(linear[h], gadgets(g))) % P
    return evaluate

mod3, mod243 = map(modular_evaluator, (3, 243))
Row = namedtuple("Row", "desc n w total pal3 exact3 coeff r3 r243")
rows, seen = [], set()
controls = {}
for g in inventories:
    children = tuple(B[x] for x in g)
    packed_g = packed_forest(children)
    mass = sum(1 + a + 3*b for a, b in g)
    for h in bases:
        l, s = h
        t = base_children[h] + children
        code = canonical(t)
        if code in seen:
            continue
        seen.add(code)
        n = 1 + l + 3*s + mass
        delta = max(3, len(t), *(1 + a + b for a, b in g))
        w, m = optimum(t, delta + 1)
        w2, m2 = optimum(t, 2)
        w3, m3 = optimum(t, 3)
        p3 = m3 if w3 == w else 0
        e3 = p3 - (m2 if w2 == w else 0)
        packed = sum(a * b for a, b in zip(packed_bases[h], packed_g)) & mask
        assert w + D <= W and packed % (1 << (bits*w)) == 0
        coeff = tuple((packed >> (bits*(w+j))) & digit for j in range(D+1))
        assert coeff[0] == m and 0 <= e3 <= p3 <= m
        r = Row((l, s, g), n, w, m, p3, e3, coeff, mod3(h, g), mod243(h, g))
        rows.append(r)
        if g == ((3, 2), (3, 2)) and h in ((5, 3), (2, 4)):
            controls[h] = (r, optimum(t, 4))

print("raw, distinct unrooted, min/max order:", 34230, len(rows),
      min(r.n for r in rows), max(r.n for r in rows))
for h in ((5, 3), (2, 4)):
    r, four = controls[h]
    print("control:", r, "four-palette optimum:", four)
    assert (r.n, r.w, r.total, r.exact3, four) == (35, 14, 1, int(h == (2, 4)), (14, 1))

def trade_stats(groups, label):
    pairs = active = participants = 0
    witness = None
    for group in groups.values():
        f = Counter(label(r) for r in group)
        if len(f) < 2:
            continue
        active += 1
        participants += len(group)
        pairs += (len(group)**2 - sum(v*v for v in f.values())) // 2
        if witness is None or group[0].n < witness[0].n:
            a = group[0]
            witness = (a, next(b for b in group if label(b) != label(a)))
    return pairs, active, participants, witness

def group_by(extra):
    g = defaultdict(list)
    for r in rows:
        g[(r.n, r.w, r.total, extra(r))].append(r)
    return g

labels = {"at-most-3": lambda r: r.pal3, "exactly-3": lambda r: r.exact3}
last = {}
for j in range(D + 1):
    groups = group_by(lambda r: r.coeff[1:j+1])
    counts = {}
    for name, lab in labels.items():
        p, a, t, witness = trade_stats(groups, lab)
        counts[name] = (p, a, t)
        if witness:
            last[name] = (j, witness)
    print("tied through w+%d (pairs, groups, trees):" % j, counts)
    if not any(x[0] for x in counts.values()):
        break
for name, (j, witness) in last.items():
    print("longest prefix", name, "through w+", j, *witness, sep="\n")
for name, key in [("q=3", lambda r: r.r3), ("q=243", lambda r: r.r243),
                  ("both", lambda r: (r.r3, r.r243))]:
    groups = group_by(key)
    for kind, lab in labels.items():
        p, a, t, witness = trade_stats(groups, lab)
        print(name, kind, "tied pairs:", p)
        if witness:
            print("modular survivor:", *witness)
```
