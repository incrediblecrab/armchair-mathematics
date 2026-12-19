```python
from collections import Counter
from random import Random
import numpy as np

# A has outdegree 3, B has indegree 3. The root is not in either class.
# q internal A->B arcs are a matching; x counts A->root, y counts root->B.
def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(rows):
    t = [0] * len(rows)
    for u, row in enumerate(rows):
        for v in vertices(row):
            t[v] |= 1 << u
    return tuple(t)

def generate(s, q, x, y, rng):
    a = s // 2
    A, B = list(range(a)), list(range(a, s))
    b = len(B)

    def contacts(cls, count):
        if q == 2 and count:
            first = rng.choice(cls[q:])
            return [first] + rng.sample([u for u in cls if u != first], count - 1)
        return rng.sample(cls, count)

    O = mask(contacts(A, x) + rng.sample(B, 3 - x))
    I = mask(rng.sample(A, 3 - y) + contacts(B, y))
    rows = [0] * s
    for i in range(q):
        rows[i] = 1 << B[i]
    for u in A:
        k = 3 - (u < q) - ((O >> u) & 1)
        rows[u] |= mask(rng.sample([v for v in A if v != u], k))
    for j, v in enumerate(B):
        k = 3 - (j < q) - ((I >> v) & 1)
        for u in rng.sample([w for w in B if w != v], k):
            rows[u] |= 1 << v

    tr = transpose(rows)
    r = [max(0, 4 - rows[u].bit_count() - ((O >> u) & 1)) for u in B]
    c = [max(0, 4 - tr[v].bit_count() - ((I >> v) & 1)) for v in A]
    h = max(sum(r), sum(c))
    if h >= s:
        return
    for seq, cap in ((r, a), (c, b)):
        while sum(seq) < h:
            seq[rng.choice([i for i, d in enumerate(seq) if d < cap])] += 1
    # Bipartite Havel-Hakimi, then degree-preserving switches.
    H = []
    for i in sorted(range(b), key=lambda i: (-r[i], rng.random())):
        targets = sorted(range(a), key=lambda j: (-c[j], rng.random()))[:r[i]]
        if any(c[j] <= 0 for j in targets):
            return
        for j in targets:
            c[j] -= 1
            H.append((B[i], j))
    assert not any(c)
    edges = set(H)
    for _ in range(2 * h):
        i, j = rng.sample(range(h), 2)
        u, v = H[i]
        w, z = H[j]
        if (u, z) not in edges and (w, v) not in edges:
            edges.difference_update((H[i], H[j]))
            H[i], H[j] = (u, z), (w, v)
            edges.update((H[i], H[j]))
    parent = list(range(s))
    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u
    for u, v in H:
        f, g = root(u), root(v)
        if f == g:
            return
        parent[f] = g
        rows[u] |= 1 << v
    return tuple(rows), O, I

# A full enumeration over U, with the opposite interior on W. For a
# uniquely reached external head v, the cheapest local separator is
# N+(U)-{v}; exactly |O intersect U| distinct far heads must be deleted.
# The transpose enumerates W with the opposite interior on U instead.
def evaluate(batch, s):
    a = s // 2
    A = (1 << a) - 1
    full = (1 << s) - 1
    B = full ^ A
    R = np.asarray([d[0] for d in batch], dtype=np.uint16)
    RT = np.asarray([transpose(d[0]) for d in batch], dtype=np.uint16)
    U = np.arange(1 << s, dtype=np.uint16)
    pc = np.asarray([i.bit_count() for i in range(1 << s)], dtype=np.uint8)
    required = np.minimum(3, s + 1 - pc[U])
    strong = np.ones(len(batch), dtype=bool)
    witnesses = [{} for d in batch]
    for rev, (rows, tr, tails, heads, port_idx) in enumerate(
            ((R, RT, B, A, 1), (RT, R, A, B, 2))):
        ports = np.asarray([d[port_idx] for d in batch], dtype=np.uint16)
        shape = (len(batch), 1 << s)
        nb = np.zeros(shape, dtype=np.uint16)
        multiple = np.zeros_like(nb)
        heavyheads = np.zeros_like(nb)
        for u in range(s):
            k = 1 << u
            old, new = slice(0, k), slice(k, 2*k)
            row = rows[:, u, None]
            nb[:, new] = nb[:, old] | row
            multiple[:, new] = multiple[:, old] | (nb[:, old] & row)
            heavyheads[:, new] = heavyheads[:, old] | (
                (row & heads) if tails & k else 0)
        outside = nb & (full ^ U)
        degree = pc[outside]
        contact = pc[ports[:, None] & U]
        strong &= np.all((degree[:, 1:] + (contact[:, 1:] != 0)) >= required[1:], axis=1)
        possible = outside & ~multiple & heavyheads
        possible[(degree + contact > 3) | ~strong[:, None]] = 0
        for i, shore in zip(*np.nonzero(possible)):
            shore = int(shore)
            for v in vertices(int(possible[i, shore])):
                pred = int(tr[i, v]) & shore
                assert pred.bit_count() == 1
                u = pred.bit_length() - 1
                e = (v, u) if rev else (u, v)
                witnesses[i].setdefault(e, (rev, shore, int(outside[i, shore]) ^ (1 << v)))
    return strong, witnesses

profiles = [(3, 0, 0), (3, 1, 0), (3, 1, 1), (2, 1, 1), (2, 2, 1)]
trials = 4096
for s in (9, 10, 11):
    best = None
    allpass = 0
    for q, x, y in profiles:
        seed = 261014979 + 10000*s + 100*q + 10*x + y
        rng = Random(seed)
        sides = set()
        for _ in range(trials):
            d = generate(s, q, x, y, rng)
            if d is not None:
                sides.add(d)
        sides = sorted(sides)
        histogram = Counter()
        for off in range(0, len(sides), 96):
            batch = sides[off:off+96]
            strong, ws = evaluate(batch, s)
            for d, ok, cert in zip(batch, strong, ws):
                if not ok:
                    continue
                rows, O, I = d
                a = s // 2
                H = {(u, v) for u in range(a, s) for v in vertices(rows[u] & ((1 << a)-1))}
                assert cert.keys() <= H
                missing = sorted(H - cert.keys())
                histogram[len(missing)] += 1
                key = (len(missing), -len(cert), d)
                if best is None or key < best[0]:
                    best = (key, (q, x, y), sorted(cert.items()), missing)
                if not missing:
                    allpass += 1
        print("rooted", s, "profile", (q,x,y), "attempts", trials,
              "distinct_forest_sides", len(sides), "strong_closures", sum(histogram.values()),
              "all_internal_heavy_pass", histogram[0],
              "unwitnessed_hist", sorted(histogram.items()), flush=True)
    print("ORDER", s, "all_pass", allpass, "best (key=(missing,-critical,(rows,O,I)),"
          " profile, local certificates (reverse,shore,T), missing arcs):", best, flush=True)
```
