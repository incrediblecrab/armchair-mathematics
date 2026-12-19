```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm

# A disk of dual triangles has oriented boundary B. Attach at its last-first
# edge, then close every boundary vertex that has reached its prescribed degree.
def spirals(ds, adj, B, triangles):
    k = len(ds)
    if k == 20:
        return
    for d in (5, 6):
        if ds.count(d) == (12 if d == 5 else 8):
            continue
        deg = ds + (d,)
        a = list(adj) + [(1 << B[0]) | (1 << B[-1])]
        a[B[0]] |= 1 << k
        a[B[-1]] |= 1 << k
        b = list(B) + [k]
        t = list(triangles) + [(B[0], B[-1], k)]
        while True:
            if any(a[v].bit_count() > deg[v] for v in b):
                break
            i = next((i for i, v in enumerate(b) if a[v].bit_count() == deg[v]), None)
            if i is None:
                yield from spirals(deg, a, b, t)
                break
            if len(b) == 3:
                if all(a[v].bit_count() == deg[v] for v in b):
                    yield deg, t + [tuple(reversed(b))]
                break
            u, v, w = b[i-1], b[i], b[(i+1) % len(b)]
            if a[u] & (1 << w):
                break
            a[u] |= 1 << w
            a[w] |= 1 << u
            t.append((w, v, u))
            b.pop(i)

# A rooted oriented rotation system has a deterministic BFS labeling.
# Store all dart roots and both orientations of each new representative.
def rooted(rot, u, v):
    order = [(u, v)]
    labels = {u: 0}
    out = bytearray()
    for x, start in order:
        nbrs = []
        y = start
        while True:
            if y not in labels:
                labels[y] = len(labels)
                order.append((y, x))
            nbrs.append(labels[y])
            y = rot[x, y]
            if y == start:
                break
        out.append(len(nbrs))
        out.extend(nbrs)
    return bytes(out)

def mwis(adj, w):
    @lru_cache(None)
    def opt(mask):
        if not mask:
            return 0, 0
        bit = mask & -mask
        v = bit.bit_length() - 1
        rest = mask ^ bit
        a, I = opt(rest)
        b, J = opt(rest & ~adj[v])
        return (b + w[v], J | bit) if b + w[v] > a else (a, I)
    ans = opt(sum(1 << v for v, weight in enumerate(w) if weight))
    opt.cache_clear()
    return ans

# Exact packing LP: maximize sum(x) with (1 + |I intersect F|) x <= 1
# for each current row I. Slack variables give an initial feasible basis.
def packing(rows):
    m, f = len(rows), 12
    T = [[Q(v) for v in list(row) + [int(i == j) for j in range(m)] + [1]]
         for i, row in enumerate(rows)]
    T.append([Q(-1)] * f + [Q(0)] * (m + 1))
    basis = list(range(f, f + m))
    while True:
        j = next((j for j, v in enumerate(T[-1][:-1]) if v < 0), None)
        if j is None:
            break
        i = min((i for i in range(m) if T[i][j] > 0),
                key=lambda i: (T[i][-1] / T[i][j], basis[i]))
        p = T[i][j]
        T[i] = [v / p for v in T[i]]
        for h in range(m + 1):
            if h != i and T[h][j]:
                p = T[h][j]
                T[h] = [a - p*b for a, b in zip(T[h], T[i])]
        basis[i] = j
    x = [Q(0)] * f
    for i, j in enumerate(basis):
        if j < f:
            x[j] = T[i][-1]
    y = T[-1][f:-1]
    assert sum(x) == sum(y) == T[-1][-1] and min(x + y) >= 0
    return x, y

def test(ds, tri, rot, owner):
    n = len(tri)
    adj = [0] * n
    for (u, v), i in owner.items():
        j = owner[v, u]
        assert i != j
        adj[i] |= 1 << j
    assert all(s.bit_count() == 3 for s in adj)
    assert all(not (adj[i] & adj[j]) for i in range(n) for j in range(i)
               if adj[i] >> j & 1)
    cycles = []
    for u, d in enumerate(ds):
        if d == 5:
            start = min(v for x, v in rot if x == u)
            v, cyc = start, []
            while True:
                cyc.append(owner[u, v])
                v = rot[u, v]
                if v == start:
                    break
            assert len(set(cyc)) == 5 and all(adj[j] >> cyc[i-1] & 1
                                               for i, j in enumerate(cyc))
            cycles.append(cyc)
    assert len(cycles) == 12
    faces = [sum(1 << v for v in cyc) for cyc in cycles]
    def vertex_weights(a):
        return [sum(c for c, F in zip(a, faces) if F >> v & 1) for v in range(n)]
    def hits(I):
        assert all(not (I & adj[v]) for v in range(n) if I >> v & 1)
        return [(I & F).bit_count() for F in faces]

    seq = ''.join(map(str, ds))
    best, I = mwis(adj, vertex_weights([1]*12))
    h = hits(I)
    assert max(h) <= 2 and sum(h) == best
    if best == 24:
        assert h == [2]*12
        print(n, seq, "D=0 saturating_mask="+hex(I), flush=True)
        return Q(0)

    sets, rows = [I], [[1+v for v in h]]
    while True:
        x, y = packing(rows)
        scale = lcm(*(v.denominator for v in x))
        a = [int(scale*v) for v in x]
        g = gcd(*a)
        a = [v//g for v in a]
        w = vertex_weights(a)
        best, I = mwis(adj, w)
        h = hits(I)
        assert best == sum(c*v for c, v in zip(a, h))
        D = 2 - Q(best, sum(a))
        upper = 3 - 1/sum(x)
        if D == upper:
            probs = [(J, mass/sum(y)) for J, mass in zip(sets, y) if mass]
            assert sum(p for J, p in probs) == 1
            assert max(sum(p*(2-(J & F).bit_count()) for J, p in probs)
                       for F in faces) == D
            assert sum(w) == 5*sum(a)
            print(n, seq, "D="+str(D), "pentagon_coeff_numerators=", a,
                  "dual_distribution=", [(hex(J), str(p)) for J, p in probs],
                  flush=True)
            if D > Q(1,8):
                assert 8*best < 3*sum(w)
                print("COUNTEREXAMPLE neighbors=", [[j for j in range(n) if s >> j & 1]
                                                    for s in adj],
                      "pentagons=", cycles, "vertex_weights=", w,
                      "alpha_w=", best, "w(V)=", sum(w), flush=True)
            return D
        assert D < upper and I not in sets
        sets.append(I)
        rows.append([1+v for v in h])

seen = set()
results = defaultdict(Counter)
for seed in product((5, 6), repeat=3):
    for ds, tri in spirals(seed, [6, 5, 3], [0, 1, 2], [(0, 1, 2)]):
        rot, owner = {}, {}
        for i, (a, b, c) in enumerate(tri):
            for u, v, w in ((a,b,c), (b,c,a), (c,a,b)):
                assert (u,v) not in rot
                rot[u,v], owner[u,v] = w, i
        assert all((v,u) in rot for u,v in rot)
        if rooted(rot, 0, 1) in seen:
            continue
        rev = {(u,w): v for (u,v),w in rot.items()}
        for direction in (rot, rev):
            seen.update(rooted(direction, u, v) for u, v in rot)
        D = test(ds, tri, rot, owner)
        results[len(tri)][D] += 1

counts = [sum(results[n].values()) for n in range(20, 37, 2)]
print("Isomer counts C20,C22,...,C36:", counts)
print("Exact D histograms:", {n: {str(d): c for d,c in sorted(results[n].items())}
                              for n in range(20, 37, 2)})
assert counts == [1, 0, 1, 1, 2, 3, 6, 6, 15], "Incomplete relative to the fullerene census"
```
