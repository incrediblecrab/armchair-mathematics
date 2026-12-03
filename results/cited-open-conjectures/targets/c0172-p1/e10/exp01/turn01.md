```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from shutil import which
import networkx as nx
import numpy as np

def masks(G):
    return tuple(sum(1 << w for w in G[v]) for v in range(len(G)))

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((v, w) for v, s in enumerate(A) for w in vertices(s) if v < w)
    return G

def fingerprint(A):
    d = tuple(s.bit_count() for s in A)
    return tuple(sorted((d[i], tuple(sorted(d[j] for j in vertices(s))))
                        for i, s in enumerate(A)))

def new_rep(A, buckets):
    G = graph(A)
    bucket = buckets[fingerprint(A)]
    if any(nx.is_isomorphic(G, H) for H in bucket):
        return None
    bucket.append(G)
    return G

def augment(parents):
    for A in parents:
        n = len(A)
        cut = set(nx.articulation_points(graph(A)))
        noncut = [i for i in range(n) if i not in cut]
        for s in range(1, 1 << n):
            d = s.bit_count()
            # Last vertex can be chosen minimum-degree among non-cut vertices.
            # With >=2 attachments, every old non-cut vertex remains non-cut.
            if d > 1 and any(A[i].bit_count() + ((s >> i) & 1) < d for i in noncut):
                continue
            yield tuple(a | (((s >> i) & 1) << n) for i, a in enumerate(A)) + (s,)

def star_tables(n):
    rows = [(0,)]
    for _ in range(1, n):
        rows = [r + (x,) for r in rows for x in range(min(3, max(r) + 1) + 1)]
    a = np.array(rows, dtype=np.uint8)
    bits = np.uint8(1) << a
    pop = np.array([x.bit_count() for x in range(16)], dtype=np.uint8)
    allrows = (1 << len(rows)) - 1
    good = {}
    for k in range(2, min(5, n) + 1):
        for S in combinations(range(n), k):
            b = np.bitwise_or.reduce(bits[:, S], axis=1)
            ok = pop[b] >= min(k, 3)
            good[sum(1 << i for i in S)] = int.from_bytes(
                np.packbits(ok, bitorder="little").tobytes(), "little")
    return allrows, good

def minimal_conflicts(A, low, high, allrows, good):
    lows = [(0, allrows)]
    for v in low:
        lows += [(s | (1 << v), z & good[A[v]]) for s, z in lows]
    full = lows[-1][1]
    for k in (2, 3):
        for T in combinations(high, k):
            tbits = [good[A[v]] for v in T]
            zt = allrows
            for b in tbits:
                zt &= b
            if full & zt:
                continue
            drops = []
            for j in range(k):
                z = allrows
                for h, b in enumerate(tbits):
                    if h != j:
                        z &= b
                drops.append(z)
            minimal = []
            # Numeric mask order is a linear extension of subset inclusion.
            for s, z in lows:
                if z & zt or any((s & m) == m for m in minimal):
                    continue
                minimal.append(s)
                if all(z & b for b in drops):
                    yield T, s, not all(full & b for b in drops)

def embeddings(G):
    # Insert leaves into corners, or insert a chord between two occurrences
    # on the same face. Restricting any final embedding reverses these steps.
    remaining = set(tuple(sorted(e)) for e in G.edges())
    u, v = max(remaining, key=lambda e: (sum(G.degree(x) for x in e), e))
    remaining.remove((u, v))
    seen = {u, v}
    ops = []
    while remaining:
        internal = [e for e in remaining if set(e) <= seen]
        if internal:
            a, b = min(internal)
            ops.append((a, b, False))
        else:
            e = max((e for e in remaining if set(e) & seen),
                    key=lambda e: (len(set(G[next(x for x in e if x not in seen)]) & seen), e))
            a, b = e if e[0] in seen else e[::-1]
            seen.add(b)
            ops.append((a, b, True))
        remaining.remove(tuple(sorted((a, b))))

    def rec(F, step):
        if step == len(ops):
            yield F
            return
        a, b, leaf = ops[step]
        for h, f in enumerate(F):
            if a not in f or (not leaf and b not in f):
                continue
            rest = F[:h] + F[h+1:]
            for i, x in enumerate(f):
                if x != a:
                    continue
                if leaf:
                    yield from rec(rest + (f[:i+1] + (b, a) + f[i+1:],), step+1)
                else:
                    for j, y in enumerate(f):
                        if y == b:
                            p, q = sorted((i, j))
                            yield from rec(rest + (f[p:q+1], f[q:] + f[:p+1]), step+1)

    yield from rec(((u, v),), 0)

def fill(G, F, outer, locked):
    edges = {tuple(sorted(e)) for e in G.edges()}
    faces = []
    fresh = len(G)
    for h, walk in enumerate(F):
        if h == outer:
            continue
        f = list(walk)
        while len(f) > 3:
            i = next((i for i, x in enumerate(f) if x in locked), None)
            if i is None:
                break
            a, x, b = f[i-1], f[i], f[(i+1) % len(f)]
            e = tuple(sorted((a, b)))
            # The angle at x must become the triangle axb. An existing ab
            # on another side cannot be added again to this nontriangular face.
            if a == b or a in locked or b in locked or e in edges:
                return None
            edges.add(e)
            faces.append((a, x, b))
            del f[i]
        if len(f) == 3:
            faces.append(tuple(f))
        elif len(set(f)) == len(f):
            for i, a in enumerate(f):
                faces.append((a, f[(i+1) % len(f)], fresh))
            fresh += 1
        else:
            # One fresh inner-ring vertex per occurrence handles cut vertices.
            r = list(range(fresh, fresh + len(f)))
            fresh += len(f)
            for i, a in enumerate(f):
                j = (i+1) % len(f)
                faces.extend(((a, f[j], r[j]), (a, r[j], r[i]), (r[i], r[j], fresh)))
            fresh += 1
    return (F[outer], *faces)

def certify(A, T, L, F):
    darts = Counter((f[i-1], x) for f in F for i, x in enumerate(f))
    assert all(x != y and c == darts[y, x] == 1 for (x, y), c in darts.items())
    H = nx.Graph()
    H.add_edges_from(darts)
    assert nx.is_connected(H) and len(H) - H.number_of_edges() + len(F) == 2
    assert all(len(f) == len(set(f)) == 3 for f in F[1:])
    for v in H:
        turns = {f[i-1]: f[(i+1) % len(f)] for f in F for i, x in enumerate(f) if x == v}
        x = next(iter(H[v]))
        cycle = set()
        while x not in cycle:
            cycle.add(x)
            x = turns[x]
        assert cycle == set(H[v])
    locked = set(T) | set(vertices(L))
    assert all(set(H[v]) == set(vertices(A[v])) for v in locked)
    # Independent unrestricted count: branch on all four labeled colors of
    # each old vertex first. A failed locked star rules out every completion.
    survivors = sum(all(len({c[w] for w in H[v]}) >= min(3, H.degree(v))
                        for v in locked) for c in product(range(4), repeat=len(A)))
    assert survivors == 0
    print("COUNTEREXAMPLE", "targets", T, "low", tuple(vertices(L)),
          "outer_then_bounded", F, "old_assignments", 4**len(A),
          "surviving_prefixes", survivors, "unrestricted_final_maps", 0, flush=True)

def scan(n, stream, known_simple_planar_unique):
    allrows, good = star_tables(n)
    seen = defaultdict(list)
    stats, hist, sample = Counter(), Counter(), {}
    for A in stream:
        stats["presentations"] += 1
        high = [v for v, s in enumerate(A) if s.bit_count() in (4, 5)]
        if len(high) < 2:
            continue
        low = [v for v, s in enumerate(A) if s.bit_count() in (2, 3)]
        z = allrows
        for v in low + high:
            z &= good[A[v]]
        if z:
            continue
        if known_simple_planar_unique:
            G = graph(A)
        else:
            G = new_rep(A, seen)
            if G is None or not nx.check_planarity(G)[0]:
                continue
        conflicts = list(minimal_conflicts(A, low, high, allrows, good))
        if not conflicts:
            continue
        stats["distinct_coupled_cores"] += 1
        for T, L, hidden in conflicts:
            h = (len(T), L.bit_count())
            hist[h] += 1
            if hidden:
                stats["minimal_markings_hidden_by_full_low_set"] += 1
            if h not in sample:
                sample[h] = (nx.to_graph6_bytes(G, header=False).strip().decode(),
                             T, tuple(vertices(L)))
        locksets = {tuple(sorted(set(T) | set(vertices(L)))): (T, L) for T, L, _ in conflicts}
        for F in embeddings(G):
            assert len(F) == 2 - len(G) + G.number_of_edges()
            stats["labeled_sphere_embeddings"] += 1
            for lock, (T, L) in locksets.items():
                for h in range(len(F)):
                    stats["outer_face_lock_tests"] += 1
                    filled = fill(G, F, h, set(lock))
                    if filled is not None:
                        certify(A, T, L, filled)
                        return True
    print("order", n, dict(stats), "minimal_markings_by_(targets,low)", dict(sorted(hist.items())),
          "examples_(graph6,targets,low)", sample, flush=True)
    return False

def main():
    atlas = defaultdict(list)
    for G in nx.graph_atlas_g():
        if 5 <= len(G) <= 7 and nx.is_connected(G) and nx.check_planarity(G)[0]:
            atlas[len(G)].append(masks(G))
    for n in (5, 6, 7):
        if scan(n, atlas[n], True):
            return
    bank8 = []
    buckets = defaultdict(list)
    for A in augment(atlas[7]):
        G = new_rep(A, buckets)
        if G is not None and nx.check_planarity(G)[0]:
            bank8.append(A)
    print("distinct_connected_planar_order8", len(bank8), flush=True)
    if scan(8, bank8, True):
        return
    if scan(9, augment(bank8), False):
        return
    print("larger-order generator availability",
          {s: bool(which(s)) for s in ("geng", "nauty-geng", "plantri")}, flush=True)

main()
```
