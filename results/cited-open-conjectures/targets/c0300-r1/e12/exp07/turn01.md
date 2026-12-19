```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

h = (3, 5, 7, 9, 10)
spokes = list(zip(h, range(11, 16)))
paths = [(0, 1, 2, 3, 4, 0), (4, 5, 6, 0), (6, 7, 8, 1),
         (8, 9, 10, 2), (11, 12, 13, 14, 15, 11)]
fixed = []
for path in paths:
    for u, v in zip(path, path[1:]):
        switch = {u, v} in ({3, 4}, {11, 12})
        for b in range(2):
            fixed.append((u + 16*b, v + 16*(b ^ switch)))

def lift(i, b):
    u, v = spokes[i]
    return u + 16*b, v + 16*b

cover = nx.Graph(fixed + [lift(i, b) for i in range(5) for b in range(2)])
assert len(cover) == 32 and all(d == 3 for _, d in cover.degree())
assert nx.is_connected(cover) and nx.check_planarity(cover)[0]
assert not any(nx.triangles(cover).values())

masks3 = [m for m in range(256) if m.bit_count() == 3]

@lru_cache(None)
def interiors(a, b, length):
    if length == 2:
        return next((x,) for x in masks3 if not (x & (a | b)))
    return next((x, y) for x in masks3 if not (a & x)
                for y in masks3 if not ((x | b) & y))

def check_expansion(m, direct, pairs, length_bits):
    assert len(m) == 32 and all(x.bit_count() == 3 for x in m)
    assert all(not (m[u] & m[v]) for u, v in direct)
    for i, (u, v) in enumerate(pairs):
        length = 2 + ((length_bits >> i) & 1)
        seq = (m[u],) + interiors(m[u], m[v], length) + (m[v],)
        assert all(x.bit_count() == 3 for x in seq)
        assert all(not (x & y) for x, y in zip(seq, seq[1:]))

def X(v, c):
    return 1 + 8*v + c

def solver_for(direct, pairs):
    cnf = []
    for v in range(32):
        row = [X(v, c) for c in range(8)]
        cnf.extend(list(t) for t in combinations(row, 6))
        cnf.extend([-x for x in t] for t in combinations(row, 4))
    for u, v in direct:
        cnf.extend([ -X(u, c), -X(v, c)] for c in range(8))
    # Fix color names at a direct edge, without identifying the sheets.
    for c in range(8):
        cnf.append([X(0, c) if c < 3 else -X(0, c)])
        cnf.append([X(1, c) if 3 <= c < 6 else -X(1, c)])
    switches = []
    for i, (u, v) in enumerate(pairs):
        gate = 297 + i
        switches.append(gate)
        joint = []
        for c in range(8):
            z, a, b = 257 + 8*i + c, X(u, c), X(v, c)
            cnf.extend(([-z, a], [-z, b], [z, -a, -b]))
            joint.append(z)
        cnf.append([gate] + joint)  # length 2: at least one joint row
        cnf.extend([-gate, -a, -b, -c] for a, b, c in combinations(joint, 3))
    return Minisat22(bootstrap_with=cnf), switches

def all_alphas(direct, pairs):
    # Condition on the ten actual path endpoints. Optimize over all other
    # branch vertices by the exact independent-set include/exclude recurrence.
    adj = [0]*32
    for u, v in direct:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    ends = [v for pair in pairs for v in pair]
    remainder = ((1 << 32) - 1) ^ sum(1 << v for v in ends)
    @lru_cache(None)
    def alpha(q):
        if not q:
            return 0
        bit = q & -q
        v = bit.bit_length() - 1
        return max(alpha(q ^ bit), 1 + alpha(q & ~(bit | adj[v])))
    best = [0]*32
    for t in range(1024):
        selected = forbidden = 0
        for j, v in enumerate(ends):
            if (t >> j) & 1:
                selected |= 1 << v
                forbidden |= adj[v]
        if selected & forbidden:
            continue
        a = t.bit_count() + alpha(remainder & ~forbidden)
        neither = both = 0
        for i in range(5):
            pair = (t >> (2*i)) & 3
            neither |= (pair == 0) << i
            both |= (pair == 3) << i
        for k in range(32):
            # Length 2 adds one iff neither endpoint is selected;
            # length 3 adds one iff not both are selected.
            val = a + (neither & ~k).bit_count() + (k & ~both).bit_count()
            best[k] = max(best[k], val)
    return best

seed = 10  # low bit first: sheets 01010, lengths 23232
stats = Counter()
misses = []
law_counts = []
for s in [seed] + [s for s in range(0, 32, 2) if s != seed]:
    pairs = [lift(i, (s >> i) & 1) for i in range(5)]
    direct = fixed + [lift(i, 1 ^ ((s >> i) & 1)) for i in range(5)]
    assert nx.is_connected(nx.Graph(direct))
    alphas = all_alphas(direct, pairs)
    for k, a in enumerate(alphas):
        stats[37 + k.bit_count(), a] += 1
    pending, tried = set(range(32)), set()
    count = 0
    slv, gates = solver_for(direct, pairs)
    with slv:
        order = ([seed] if s == seed else []) + list(range(32))
        for k in order:
            if k not in pending or k in tried:
                continue
            tried.add(k)
            assumptions = [g if (k >> i) & 1 else -g for i, g in enumerate(gates)]
            slv.conf_budget(18000)
            if slv.solve_limited(assumptions=assumptions) is not True:
                continue  # never interpret failure of an eight-row search as LP failure
            pos = set(x for x in slv.get_model() if x > 0)
            m = [sum(1 << c for c in range(8) if X(v, c) in pos) for v in range(32)]
            joint = [(m[u] & m[v]).bit_count() for u, v in pairs]
            covered = {j for j in pending if all(
                (t <= 2 if (j >> i) & 1 else t >= 1) for i, t in enumerate(joint))}
            assert k in covered
            for j in covered:
                check_expansion(m, direct, pairs, j)
            if s == k == seed:
                print("SEED masks by vertex 0..31:", bytes(m).hex(),
                      "joint numerators /8:", joint, "alpha:", alphas[k], flush=True)
            pending -= covered
            count += 1
    law_counts.append((s, count, 32-len(pending)))
    misses.extend((s, j) for j in sorted(pending))
print("sheet bits, distinct laws used, length vectors certified:", law_counts)
print("exact (n,alpha): multiplicity:", sorted(stats.items()))
print("eight-row certificates:", 512-len(misses), "/ 512")
print("not yet certified (sheet bits,length bits):", misses)
```
