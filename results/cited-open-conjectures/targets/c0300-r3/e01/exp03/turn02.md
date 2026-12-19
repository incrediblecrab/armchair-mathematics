```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations
import networkx as nx
from pysat.solvers import Minisat22

# Resolve the 72-way tie in the ranking: try to certify every pair of
# rooted pieces using eight equally probable labels and an exact mask coupling.
def face(a, b, c):
    return tuple(sorted((a, b, c)))

def incidences(fs):
    d = defaultdict(list)
    for a, b, c in sorted(fs):
        d[a, b].append(c)
        d[a, c].append(b)
        d[b, c].append(a)
    return d

def triangulations(n):
    fs = set(combinations(range(4), 3))
    for v in range(4, n):
        a, b, c = min(fs)
        fs.remove((a, b, c))
        fs.update((face(a, b, v), face(b, c, v), face(a, c, v)))
    queue, seen = deque(), defaultdict(list)

    def insert(fs):
        d = incidences(fs)
        g = nx.Graph()
        g.add_edges_from(d.keys())
        deg = dict(g.degree())
        sig = tuple(sorted(tuple(sorted(deg[u] for u in g[v])) for v in g))
        if not any(nx.is_isomorphic(g, h) for h in seen[sig]):
            seen[sig].append(g)
            queue.append((fs, d, min(deg.values())))

    insert(fs)
    while queue:
        fs, d, md = queue.popleft()
        yield fs, d, md
        for (a, b), (c, e) in d.items():
            if tuple(sorted((c, e))) not in d:
                insert(fs.difference((face(a, b, c), face(a, b, e))).union(
                    (face(c, e, a), face(c, e, b))))

parents = []
for n, expected in zip(range(4, 11), (1, 1, 2, 5, 14, 50, 233)):
    count = 0
    for fs, d, md in triangulations(n):
        count += 1
        if md >= 4:
            ix = {f: i for i, f in enumerate(sorted(fs))}
            g = nx.Graph()
            g.add_nodes_from(range(len(fs)))
            for (a, b), (c, e) in d.items():
                g.add_edge(ix[face(a, b, c)], ix[face(a, b, e)])
            assert set(dict(g.degree()).values()) == {3} and not any(nx.triangles(g).values())
            parents.append(g)
    assert count == expected
g = nx.complete_graph(4)
g.remove_edges_from([(0, 1), (2, 3)])
nx.add_path(g, [0, 4, 5, 1])
nx.add_path(g, [2, 6, 7, 3])
parents.append(g)

pieces = []
for g in parents:
    autos = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    unseen = {v for v in g if g.degree(v) == 3}
    while unseen:
        r = min(unseen)
        unseen -= {a[r] for a in autos}
        order = sorted(g[r]) + sorted(set(g) - {r} - set(g[r]))
        ix = {v: i for i, v in enumerate(order)}
        h = nx.Graph()
        h.add_nodes_from(range(len(order)))
        h.add_edges_from((ix[u], ix[v]) for u, v in g.edges() if r not in (u, v))
        pieces.append(h)
assert len(pieces) == 85

# A profile lists how many labels have each of the eight exact terminal masks.
# Fix the first 3-set and take one representative of each overlap with the second.
profiles = set()
for overlap in range(4):
    a = {0, 1, 2}
    b = set(range(overlap)) | set(range(3, 6-overlap))
    for c in combinations(range(8), 3):
        counts = Counter(int(i in a) + 2*(i in b) + 4*(i in c) for i in range(8))
        profiles.add(tuple(counts[m] for m in range(8)))
seeds = [(3,1,1,0,1,0,0,2), (4,0,0,1,0,1,1,1), (2,1,1,1,1,1,1,0)]
assert set(seeds) <= profiles

@lru_cache(None)
def slots(profile):
    return tuple(m for m in range(8) for _ in range(profile[m]))

def extensions(h, candidates):
    def var(v, k):
        return 1 + 8*v + k
    cnf = []
    for v in h:
        for cs in combinations(range(8), 6):
            cnf.append([var(v, c) for c in cs])
        for cs in combinations(range(8), 4):
            cnf.append([-var(v, c) for c in cs])
    for u, v in h.edges():
        for c in range(8):
            cnf.append([-var(u, c), -var(v, c)])
    certs = {}
    with Minisat22(bootstrap_with=cnf) as sol:
        for p in candidates:
            ms = slots(p)
            fixed = [var(v,c) if m & (1 << v) else -var(v,c)
                     for c, m in enumerate(ms) for v in range(3)]
            if sol.solve(assumptions=fixed):
                pos = set(x for x in sol.get_model() if x > 0)
                color = tuple(sum(1 << c for c in range(8) if var(v,c) in pos)
                              for v in range(len(h)))
                assert all(x.bit_count() == 3 for x in color)
                assert all(not (color[u] & color[v]) for u, v in h.edges())
                assert tuple(sum(1 << v for v in range(3) if color[v] & (1 << c))
                             for c in range(8)) == ms
                certs[p] = color
    return certs

perms = tuple(permutations(range(3)))

@lru_cache(None)
def couple(p, q, perm):
    left = [sum(1 << perm[v] for v in range(3) if m & (1 << v)) for m in slots(p)]
    right = slots(q)
    owner = [-1]*8
    def augment(i, seen):
        for j in range(8):
            if j not in seen and not (left[i] & right[j]):
                seen.add(j)
                if owner[j] < 0 or augment(owner[j], seen):
                    owner[j] = i
                    return True
        return False
    if not all(augment(i, set()) for i in range(8)):
        return None
    pairing = tuple(owner.index(i) for i in range(8))
    assert sorted(pairing) == list(range(8))
    assert all(not (left[i] & right[j]) for i, j in enumerate(pairing))
    return pairing

certs = [extensions(h, seeds) for h in pieces]
print("rooted pieces:", len(pieces), "seed profile extension counts:",
      [sum(p in cs for cs in certs) for p in seeds], flush=True)

def check(cases):
    missing = []
    for i, j, perm in cases:
        for p in certs[i]:
            for q in certs[j]:
                pairing = couple(p, q, perm)
                if pairing is not None:
                    # Check the three actual cut edges on the eight sampled labels.
                    A, B = certs[i][p], certs[j][q]
                    assert all(not ((A[v] >> c) & (B[perm[v]] >> pairing[c]) & 1)
                               for v in range(3) for c in range(8))
                    break
            else:
                continue
            break
        else:
            missing.append((i, j, perm))
    return missing

cases = [(i, j, perm) for i in range(len(pieces)) for j in range(i, len(pieces)) for perm in perms]
missing = check(cases)
print("cases not yet certified by three seed profiles:", len(missing), flush=True)
if missing:
    extra = sorted(profiles - set(seeds))
    for i in sorted({i for a, b, _ in missing for i in (a, b)}):
        certs[i].update(extensions(pieces[i], extra))
    missing = check(missing)

common = [p for p in sorted(profiles)
          if all(p in cs for cs in certs) and all(couple(p, p, pi) is not None for pi in perms)]
print("exact (8:3) coupling certificates / cases:", len(cases)-len(missing), "/", len(cases))
print("verified single profiles usable for every piece and matching:", common)
for p in common:
    print("profile:", p, "label masks:", slots(p), "identity cut label pairing:", couple(p,p,perms[0]))
print("uncertified cases (NOT fractional obstructions):", len(missing))
for i, j, pi in missing[:12]:
    print("unresolved:", nx.to_graph6_bytes(pieces[i], header=False).strip(),
          nx.to_graph6_bytes(pieces[j], header=False).strip(), pi)
```
