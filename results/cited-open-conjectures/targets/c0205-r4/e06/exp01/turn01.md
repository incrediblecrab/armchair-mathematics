```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, product

V = range(17)
P_inputs, Q_outputs = (0, 3, 6), (3, 6, 0)
triples = ((0, 1, 2), (2, 3, 4), (4, 5, 6))

def sides(is_q):
    result = []
    anchors = Q_outputs if is_q else P_inputs
    for offsets in combinations(range(1, 7), 3):
        start = {(i, (i + d) % 7) for i in range(7) for d in offsets}
        for ds in product(offsets, repeat=3):
            if is_q:
                removed = tuple(((i - d) % 7, i) for i, d in zip(anchors, ds))
                deficits = [u for u, v in removed]
            else:
                removed = tuple((i, (i + d) % 7) for i, d in zip(anchors, ds))
                deficits = [v for u, v in removed]
            if 2 not in deficits or 4 not in deficits:
                continue
            deficits.remove(2)
            deficits.remove(4)
            (extra,) = deficits
            shift = 7 if is_q else 0
            arcs = frozenset((u + shift, v + shift) for u, v in start.difference(removed))
            result.append((offsets, removed, extra, arcs))
    assert len({x[3] for x in result}) == len(result)
    return result

ps, qs = sides(False), sides(True)
fixed = set()
for i, triple in enumerate(triples):
    z = 14 + i
    fixed.update((7 + j, z) for j in triple)
    fixed.update((z, j) for j in triple)
    fixed.update(((P_inputs[i], z), (z, 7 + Q_outputs[i])))

# Bit t of R[u][v] is reachability in D-T[t]. Triples are auxiliary:
# a bypass of u->v must start at some w != v and then avoid u.
T = [s for size in range(4) for s in combinations(V, size)]
number = {s: i for i, s in enumerate(T)}
base = [s for s in T if len(s) <= 2]
assert (len(base), len(T)) == (154, 834)
allbits = (1 << len(T)) - 1
basebits = (1 << len(base)) - 1
gone = [sum(1 << t for t, s in enumerate(T) if u in s) for u in V]
live = [allbits ^ x for x in gone]
pair = [[live[u] & live[v] for v in V] for u in V]
drop = [[1 << number[tuple(x for x in s if x != u)] if u in s else 0
         for s in T] for u in V]

def analyze(out):
    R = [[0] * 17 for _ in V]
    for u in V:
        R[u][u] = live[u]
        for v in out[u]:
            R[u][v] = pair[u][v]
    for k, rk in enumerate(R):
        for i, ri in enumerate(R):
            if i != k and (ik := ri[k]):
                for j in V:
                    ri[j] |= ik & rk[j]
    bad = 0
    for u in V:
        for v in V:
            bad |= pair[u][v] & ~R[u][v]
    bad &= basebits

    bridges = {}
    for u in V:
        for v in out[u]:
            m = gone[u] & live[v]
            for w in out[u]:
                if w != v:
                    m &= ~R[w][v]
            witness = 0
            while m:
                b = m & -m
                witness |= drop[u][b.bit_length() - 1]
                m ^= b
            # In a nonstrong D-S, an arc between SCCs is not a strong bridge.
            bridges[u, v] = witness & R[v][u]
    return bad, bridges

print("Degree-compatible P,Q choices:", len(ps), len(qs),
      "by extra endpoint:", [sorted(Counter(x[2] for x in side).items()) for side in (ps, qs)],
      flush=True)
scores, failures, class_scores, frequencies = Counter(), Counter(), Counter(), Counter()
digest = sha256()
best = None
bestscore = -1
degrees = [(3, 4)] * 7 + [(4, 3)] * 7 + [(4, 4)] * 3

for p, q in product(ps, qs):
    cross = (7 + q[2], p[2])
    E = sorted(fixed | p[3] | q[3] | {cross})
    out = [[] for _ in V]
    indeg = [0] * 17
    for u, v in E:
        assert u != v
        out[u].append(v)
        indeg[v] += 1
    assert [(len(out[u]), indeg[u]) for u in V] == degrees
    heavy = [(u, v) for u, v in E if len(out[u]) > 3 and indeg[v] > 3]
    assert len(E) == 61 and len(heavy) == 19
    bad, bridges = analyze(out)
    # Stream the exact deletion/bridge table in graph enumeration order:
    # 20 LE bytes for the failure mask, then (tail byte, head byte,
    # 20 LE bytes for the bridge mask) in lexicographic arc order.
    digest.update(bad.to_bytes(20, "little"))
    for u, v in E:
        digest.update(bytes((u, v)) + bridges[u, v].to_bytes(20, "little"))
    failures[bad.bit_count()] += 1
    if bad:
        continue
    critical = [e for e in heavy if bridges[e]]
    assert all(bridges[e] for e in E if e not in heavy)
    score = len(critical)
    scores[score] += 1
    class_scores[(sum(v >= 14 for u, v in critical),
                  sum(u >= 14 for u, v in critical),
                  int(cross in critical))] += 1
    frequencies.update("cross" if e == cross else str(e) for e in critical)
    if score > bestscore:
        bestscore = score
        best = (p[:3], q[:3], cross, out, E, heavy, bridges)

print("Completions:", len(ps) * len(qs), "strong:", sum(scores.values()))
print("Number of failing deletions -> completions:", sorted(failures.items()))
print("Heavy score -> strong completions:", sorted(scores.items()))
print("(Q->Z, Z->P, Q->P) critical counts -> strong completions:", sorted(class_scores.items()))
print("Per-heavy-arc critical frequencies among strong completions:", sorted(frequencies.items()))
print("Full deletion/bridge table SHA-256:", digest.hexdigest())

if best is not None:
    p, q, cross, out, E, heavy, bridges = best
    print("Maximum:", bestscore, "of 19; maximizing completions:", scores[bestscore])
    print("First maximizer P,Q (offsets, deleted internal arcs in local labels, extra endpoint):", p, q)
    print("Cross arc:", cross, "labels P=0..6, Q=7..13, Z=14..16")
    print("Out-neighbor masks:", tuple(sum(1 << v for v in row) for row in out))
    print("(out,in) degrees:", degrees)

    # Independently verify the maximizer by ordinary graph traversal, without
    # Warshall, auxiliary triples, or the endpoint-bypass criterion.
    import networkx as nx
    D = nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from(E)
    for t, s in enumerate(base):
        H = D.copy()
        H.remove_nodes_from(s)
        assert nx.is_strongly_connected(H)
        for u, v in E:
            expected = bool(bridges[u, v] & (1 << t))
            if u in s or v in s:
                assert not expected
            else:
                H.remove_edge(u, v)
                assert (not nx.is_strongly_connected(H)) == expected
                H.add_edge(u, v)
    def first(m):
        return base[(m & -m).bit_length() - 1] if m else None
    print("Arc -> first deletion witness (None = dispensable):",
          [(e, first(bridges[e])) for e in (E if bestscore == 19 else heavy)])
    if bestscore < 19:
        e = next(e for e in [cross] + heavy if not bridges[e])
        D.remove_edge(*e)
        paths = list(nx.node_disjoint_paths(D, *e, cutoff=3))
        assert len(paths) == 3
        print("Dispensable heavy arc and three internally vertex-disjoint bypasses:", e, paths)
```
