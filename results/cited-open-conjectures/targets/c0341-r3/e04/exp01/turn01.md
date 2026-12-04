```python
from collections import Counter, deque
import networkx as nx
import numpy as np

def inspect(G):
    n = len(G)
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(edges)
    planar, emb = nx.check_planarity(G)
    assert planar
    face = {}
    nf = 0
    for u, v in edges:
        for i, j in ((u, v), (v, u)):
            if (i, j) not in face:
                f = emb.traverse_face(i, j)
                for h, z in enumerate(f):
                    face[z, f[(h + 1) % len(f)]] = nf
                nf += 1
    assert nf == m - n + 2
    # A dual edge toggles its incident faces. Omit the redundant last face.
    keep = (1 << (nf - 1)) - 1
    gen = [((1 << face[u, v]) ^ (1 << face[v, u])) & keep for u, v in edges]
    dist = [-1] * (keep + 1)
    dist[0] = 0
    q = deque([0])
    while q:
        s = q.popleft()
        for g in gen:
            t = s ^ g
            if dist[t] < 0:
                dist[t] = dist[s] + 1
                q.append(t)
    assert min(dist) == 0
    full = (1 << m) - 1
    B = np.arange(full + 1, dtype=np.int32)  # bit 1 means base path length 2
    pc = np.fromiter((i.bit_count() for i in range(full + 1)), np.int16)
    syn = np.zeros(full + 1, dtype=np.int32)
    for i, g in enumerate(gen):
        syn[1 << i:2 << i] = syn[:1 << i] ^ g
    tau = np.asarray(dist, dtype=np.int16)[syn[::-1]]

    # For terminal set S, penalize every selected-selected direct edge by 1.
    # Dropping one endpoint of a conflict never decreases the penalized score,
    # so maximizing this score gives the actual independence number.
    terms = []
    a = np.zeros(full + 1, dtype=np.int16)
    for S in range(1 << n):
        both = eq = 0
        for i, (u, v) in enumerate(edges):
            p, r = (S >> u) & 1, (S >> v) & 1
            if p == r:
                eq |= 1 << i
                if p:
                    both |= 1 << i
        c = S.bit_count() - both.bit_count()
        terms.append((S, both, eq, c))
        np.maximum(a, c + pc[B & eq], out=a)
    N = n + pc
    d = N - 2*a
    assert np.all(tau >= d)
    # From X <= kd-a-1 and (2k+3)tau <= m+|B|+2X.
    # Since tau >= d, failing at k=2 rules out every k>=2.
    # d=1 cannot violate either: a shortest odd cycle is induced and
    # already supplies k+1 independent vertices in the final graph.
    ok = (d >= 2) & (7*(tau-d) <= m-n-2*d-2)
    I = B[ok]
    stats = Counter()
    critical = Counter()
    examples = []
    if len(I):
        # Test alpha-criticality exactly by the score gain after deleting
        # an edge. On a length-2 path test both choices of deleted half.
        odd_gain = np.zeros(len(I), dtype=np.int32)
        left_gain = odd_gain.copy()
        right_gain = odd_gain.copy()
        for S, both, eq, c in terms:
            opt = (c + pc[I & eq] == a[I])
            if not np.any(opt):
                continue
            odd_gain[opt] |= both
            left = sum(1 << i for i,(u,v) in enumerate(edges)
                       if (S >> u) & 1 and not (S >> v) & 1)
            left_gain[opt] |= left
            right_gain[opt] |= full ^ (eq | left)
        crit = ((odd_gain | I) == full) & (((left_gain & right_gain) | (full ^ I)) == full)
        for mask, isc in zip(I.tolist(), crit.tolist()):
            key = (int(d[mask]), int(tau[mask]-d[mask]))
            stats[key] += 1
            if isc:
                critical[key] += 1
                if len(examples) < 3:
                    examples.append((mask, int(a[mask]), *key))
    return len(B), stats, critical, examples

cores = Counter()
profiles = Counter()
survive = Counter()
crit_survive = Counter()
by_core = []
crit_examples = []
for idx, G in enumerate(nx.graph_atlas_g()):
    if len(G) < 4 or min(dict(G.degree()).values()) < 3:
        continue
    if not nx.is_biconnected(G) or not nx.check_planarity(G)[0]:
        continue
    n, m = len(G), G.number_of_edges()
    typ = (n, "triangulation" if m == 3*n-6 else "nontriangulation")
    total, stats, critical, ex = inspect(G)
    cores[typ] += 1
    profiles[typ] += total
    survive.update(stats)
    crit_survive.update(critical)
    if stats:
        by_core.append((sum(stats.values()), sum(critical.values()), idx, n, m))
    if ex:
        crit_examples.append((idx, ex))
print("atlas biconnected simple planar cores, minimum degree >=3:")
for typ in sorted(cores):
    print(typ, "cores", cores[typ], "length-1/2 assignments", profiles[typ])
print("total cores, assignments:", sum(cores.values()), sum(profiles.values()))
print("survivors by (d,tau-d):", sorted(survive.items()))
print("alpha-critical survivors by same key:", sorted(crit_survive.items()))
print("cores with survivors:", len(by_core), "largest (count,critical,atlas_id,n,m):",
      sorted(by_core, reverse=True)[:12])
print("critical examples (atlas_id, [(length-2 mask,a,d,tau-d)]):", crit_examples[:12])
```
