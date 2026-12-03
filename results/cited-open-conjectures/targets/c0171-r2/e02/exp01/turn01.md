```python
from collections import Counter
from itertools import combinations
from math import isqrt
import networkx as nx
import numpy as np
import sympy as sp

atlas = nx.graph_atlas_g()

def rows(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def canon(A):
    def twins(v, w):
        return not ((A[v] ^ A[w]) & ~((1 << v) | (1 << w)))

    def visit(P):
        while True:
            masks = [sum(1 << v for v in cell) for cell in P]
            Q = []
            for cell in P:
                buckets = {}
                for v in cell:
                    key = tuple((A[v] & m).bit_count() for m in masks)
                    buckets.setdefault(key, []).append(v)
                Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        for i, cell in enumerate(P):
            reps = []
            for v in cell:
                if not any(twins(v, w) for w in reps):
                    reps.append(v)
            if len(reps) > 1:
                return min(visit(P[:i] + [[v], [w for w in cell if w != v]]
                                 + P[i+1:]) for v in reps)
        order = [v for cell in P for v in cell]
        return tuple(sum(1 << j for j in range(i) if A[v] >> order[j] & 1)
                     for i, v in enumerate(order))
    return visit([list(range(len(A)))])

def cores(h):
    if h < 8:
        out = [rows(G) for G in atlas if len(G) == h and nx.is_connected(G)]
    else:
        # Delete a minimum-degree vertex. Its seven-vertex parent need not be connected.
        unique = {}
        for G in atlas:
            if len(G) != 7:
                continue
            A = rows(G)
            deg = [x.bit_count() for x in A]
            components = [sum(1 << v for v in C) for C in nx.connected_components(G)]
            for S in range(1, 128):
                d = S.bit_count()
                if d > min(deg) + 1 or any(not (S & c) for c in components):
                    continue
                if any(deg[v] + ((S >> v) & 1) < d for v in range(7)):
                    continue
                B = tuple(A[v] | (((S >> v) & 1) << 7) for v in range(7)) + (S,)
                unique.setdefault(canon(B), B)
        out = list(unique.values())
    assert len(out) == {6: 112, 7: 853, 8: 11117}[h], (h, len(out))
    return out

def cyclic(A, S):
    while S:
        T = sum(1 << v for v in range(len(A))
                if S >> v & 1 and (A[v] & S).bit_count() >= 2)
        if T == S:
            return True
        S = T
    return False

def core_dist(A, a):
    dist = [-1] * len(A)
    dist[a] = 0
    queue = [a]
    for v in queue:
        for w in range(len(A)):
            if A[v] >> w & 1 and dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist

scale = 10**12
weight = [0] + [isqrt(scale**2 // p) for p in range(1, 65)]

def search(h):
    graphs = cores(h)
    fullcore = (1 << h) - 1
    splits = [S for S in range(1, fullcore) if 3 <= S.bit_count() <= h // 2]
    # At most this many individually rounded terms occur at L=2.
    err = h * (h - 1) // 2 + 2
    state = [[0, 10**30, []] for _ in range(2)]
    eligible = pairs = maxex = 0
    batch = []

    def flush():
        nonlocal maxex
        if not batch:
            return
        B = len(batch)
        A = np.array([x[0] for x in batch], dtype=np.uint32).T.copy()
        s = np.array([x[1] for x in batch], dtype=np.int16)
        base = np.array([x[2] for x in batch], dtype=np.int64)
        masks = [(u, v, np.where(A[u] & (1 << v), np.uint32(0xffffffff), np.uint32(0)))
                 for u, v in combinations(range(h), 2)]
        for L in range(2, 2*h + 2):
            n = h + L - 1
            full = (1 << n) - 1
            reach = np.broadcast_to((np.uint32(1) << np.arange(n, dtype=np.uint32))[:, None],
                                    (n, B)).copy()
            nxt = np.empty_like(reach)
            ecc = np.zeros((n, B), dtype=np.int16)
            # Bit-parallel all-source BFS: reach[u] is the current closed ball of u.
            while True:
                unfinished = reach != full
                if not unfinished.any():
                    break
                ecc += unfinished
                nxt[:] = reach
                for u, v, mask in masks:
                    nxt[u] |= reach[v] & mask
                    nxt[v] |= reach[u] & mask
                nxt[0] |= reach[h]
                nxt[h] |= reach[0]
                nxt[1] |= reach[-1]
                nxt[-1] |= reach[1]
                nxt[h+1:] |= reach[h:-1]
                nxt[h:-1] |= reach[h+1:]
                reach, nxt = nxt, reach
            rad = ecc.min(axis=0)
            excess = rad - (L + s)//2
            assert excess.min() >= 0 and (L < 2*h or excess.max() == 0)
            maxex = max(maxex, int(excess.max()))
            lo = base + (L-2)*(scale//2) - rad.astype(np.int64)*scale
            for flag in (0, 1):
                ids = np.flatnonzero((excess > 0) == bool(flag))
                if not len(ids):
                    continue
                st = state[flag]
                st[0] += len(ids)
                bound = min(st[1], int(lo[ids].min()))
                if bound < st[1]:
                    st[1] = bound
                    st[2] = [x for x in st[2] if x[0] <= bound + err]
                for i in ids[lo[ids] <= bound + err]:
                    _, si, _, H, a, b = batch[i]
                    st[2].append((int(lo[i]), L, H, a, b, si, int(rad[i])))
        batch.clear()

    for H in graphs:
        if not any(cyclic(H, S) and cyclic(H, fullcore ^ S) for S in splits):
            continue
        eligible += 1
        deg = [x.bit_count() for x in H]
        E = [(u, v) for u, v in combinations(range(h), 2) if H[u] >> v & 1]
        D = [core_dist(H, a) for a in range(h)]
        for a, b in combinations(range(h), 2):
            if deg[a] == deg[b]:
                continue
            pairs += 1
            d = deg.copy()
            d[a] += 1
            d[b] += 1
            lo = sum(weight[d[u]*d[v]] for u, v in E) + weight[2*d[a]] + weight[2*d[b]]
            order = [a, b] + [v for v in range(h) if v != a and v != b]
            perm = tuple(sum(1 << j for j, w in enumerate(order) if H[v] >> w & 1)
                         for v in order)
            batch.append((perm, D[a][b], lo, H, a, b))
            if len(batch) == 2048:
                flush()
    flush()
    assert sum(st[0] for st in state) == 2*h*pairs
    print("h, connected cores, disjoint-cycle cores, unequal pairs, max excess:",
          h, len(graphs), eligible, pairs, maxex, flush=True)

    for flag, (count, floor_min, finalists) in enumerate(state):
        if not count:
            continue
        # Every discarded gap is strictly larger than one retained gap.
        # Compare the remaining distinct radical sums exactly.
        histograms = {}
        for low, L, H, a, b, s, r in finalists:
            assert low <= floor_min + err
            E = tuple((u, v) for u, v in combinations(range(h), 2) if H[u] >> v & 1)
            d = [x.bit_count() for x in H]
            d[a] += 1
            d[b] += 1
            hist = Counter(d[u]*d[v] for u, v in E)
            hist[2*d[a]] += 1
            hist[2*d[b]] += 1
            hist[4] += L - 2 - 2*r
            key = tuple(sorted((p, k) for p, k in hist.items() if k))
            obj = (L, E, a, b, s, r)
            if key not in histograms or obj < histograms[key]:
                histograms[key] = obj
        gap, obj = min((sum(k/sp.sqrt(p) for p, k in key), obj)
                       for key, obj in histograms.items())
        L, E, a, b, s, r = obj
        G = nx.Graph()
        G.add_edges_from(E)
        nx.add_path(G, [a, *range(h, h+L-1), b])
        ecc = [nx.eccentricity(G, v) for v in range(len(G))]
        counts = Counter(tuple(sorted((G.degree(u), G.degree(v)))) for u, v in G.edges())
        R = sum(k/sp.sqrt(i*j) for (i, j), k in counts.items())
        assert min(ecc) == r and sp.simplify(R-r-gap) == 0
        print("excess_positive, cases, exact minimum:", bool(flag), count, gap)
        print("H edges, a, b, L, s, rad:", E, a, b, L, s, r)
        print("eccentricities, degree-pair counts:", ecc, sorted(counts.items()), flush=True)

for h in (6, 7, 8):
    search(h)
```
