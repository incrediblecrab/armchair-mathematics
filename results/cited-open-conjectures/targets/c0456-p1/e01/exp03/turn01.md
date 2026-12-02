```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

def spiral(hexagons):
    target = [5 + (i in hexagons) for i in range(21)]
    deg = [2, 2, 2] + [0] * 18
    rim = [0, 1, 2]
    triangles = [(0, 1, 2)]
    for k in range(3, 20):
        l, r = 0, len(rim) - 1
        a, b = rim[l], rim[r]
        triangles.append((a, b, k))
        deg[a] += 1
        deg[b] += 1
        deg[k] = 2
        while deg[rim[l]] == target[rim[l]]:
            if r - l <= 1:
                return
            triangles.append((rim[l], rim[l + 1], k))
            l += 1
            deg[rim[l]] += 1
            deg[k] += 1
        while deg[rim[r]] == target[rim[r]]:
            if r - l <= 1:
                return
            triangles.append((rim[r - 1], rim[r], k))
            r -= 1
            deg[rim[r]] += 1
            deg[k] += 1
        if deg[k] >= target[k]:
            return
        rim = rim[l:r + 1] + [k]
    if len(rim) != target[20] or any(deg[v] + 1 != target[v] for v in rim):
        return
    triangles.extend((a, b, 20) for a, b in zip(rim, rim[1:] + rim[:1]))
    assert len(triangles) == 38
    incidence = defaultdict(list)
    for i, face in enumerate(triangles):
        for a, b in combinations(sorted(face), 2):
            incidence[a, b].append(i)
    assert len(incidence) == 57 and all(len(p) == 2 for p in incidence.values())
    dual = nx.Graph()
    dual.add_edges_from(incidence)
    assert [dual.degree(i) for i in range(21)] == target
    return dual, incidence

def roots():
    seen = defaultdict(list)
    count = 0
    for prefix in [(), (1,), (0,), (0, 1)]:
        for tail in combinations(range(2, 21), 9 - len(prefix)):
            h = prefix + tail
            data = spiral(h)
            if data is None:
                continue
            dual, inc = data
            nx.set_node_attributes(dual, {i: str(dual.degree(i)) for i in dual}, "d")
            key = nx.weisfeiler_lehman_graph_hash(dual, node_attr="d", iterations=4)
            if any(nx.is_isomorphic(dual, old) for old in seen[key]):
                continue
            seen[key].append(dual)
            R = nx.Graph()
            R.add_edges_from(inc.values())
            assert len(R) == 38 and all(d == 3 for _, d in R.degree())
            assert nx.node_connectivity(R) == 3
            assert not any(nx.triangles(R).values())
            assert all(len(set(R[u]) & set(R[v])) <= 1 for u, v in combinations(R, 2))
            count += 1
            yield h, R
            if count == 17:  # Atlas count; distinctness above is exact.
                return

def face_key(f):
    seq = tuple(f)
    return min(s[i:] + s[:i] for s in (seq, seq[::-1]) for i in range(len(s)))

def analyze(R):
    planar, emb = nx.check_planarity(R)
    assert planar
    seen = set()
    faces = [face_key(emb.traverse_face(u, v, seen))
             for u in emb for v in emb[u] if (u, v) not in seen]
    assert Counter(map(len, faces)) == {5: 12, 6: 9}
    hexes = sorted(f for f in faces if len(f) == 6)
    edges = sorted(tuple(sorted(e)) for e in R.edges())
    index = {e: 1 << i for i, e in enumerate(edges)}
    triples = []
    for j, f in enumerate(hexes):
        bits = [index[tuple(sorted((f[i], f[(i + 1) % 6])))] for i in range(6)]
        triples.append((1 << j, sum(bits[::2]), sum(bits[1::2])))
    adj = [[] for _ in range(38)]
    for (u, v), e in index.items():
        adj[u].append((1 << v, e))
        adj[v].append((1 << u, e))

    @lru_cache(None)
    def pm(mask):
        if not mask:
            return (0,)
        bit = mask & -mask
        rest = mask ^ bit
        return tuple(m | e for vb, e in adj[bit.bit_length() - 1] if vb & rest
                     for m in pm(rest ^ vb))

    def stats(matchings):
        hist = Counter()
        universal = None
        for m in matchings:
            a = b = 0
            for j, t0, t1 in triples:
                if m & t0 == t0:
                    a |= j
                elif m & t1 == t1:
                    b |= j
            hist[a, b] += 1
            if not (a | b) and universal is None:
                universal = m
        legal = [0] * 512
        for (must_choose_one, must_choose_zero), n in hist.items():
            free = 511 ^ (must_choose_one | must_choose_zero)
            sub = free
            while True:
                legal[must_choose_one | sub] += n
                if not sub:
                    break
                sub = (sub - 1) & free
        if universal is not None:
            selected = [e for i, e in enumerate(edges) if universal >> i & 1]
            assert len({v for e in selected for v in e}) == 2 * len(selected)
            assert all(universal & t != t for _, x, y in triples for t in (x, y))
        return (sum(hist.values()), hist[0, 0], min(legal), max(legal),
                legal.count(0), hex(universal) if universal is not None else None), legal

    full = (1 << 38) - 1
    s19, legal19 = stats(pm(full))
    s18, legal18 = stats(m for u, v in combinations(range(38), 2)
                         for m in pm(full ^ (1 << u) ^ (1 << v)))
    pm.cache_clear()
    assert all(n18 >= 19 * n19 for n18, n19 in zip(legal18, legal19))
    return s18, s19, [i for i, n in enumerate(legal18) if not n], legal19.count(0)

print("Per size: (total matchings, legal for every orientation, min legal, max legal,"
      " zero orientations, first universal edge mask). Edge bits index sorted root edges.", flush=True)
total = blocked = no_perfect = 0
for h, R in roots():
    s18, s19, failures, z19 = analyze(R)
    total += 1
    blocked += len(failures)
    no_perfect += z19
    print("root", total, "hex positions", h, "size18", s18, "size19", s19,
          "blocking orientations", failures, flush=True)
print("SUMMARY: roots, orientations, no legal 18, no legal 19:",
      total, 512 * total, blocked, no_perfect)
```
