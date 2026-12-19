```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def classify():
    X = range(4)
    pairs = list(combinations(X, 2))
    perms = list(permutations(X))
    masks = range(16)
    bits = np.array([[(m >> i) & 1 for i in X] for m in masks], dtype=np.uint8)
    pop = bits.sum(axis=1).astype(np.uint8)
    overlap = np.array([[bool(a & b) for b in masks] for a in masks], dtype=np.uint8)
    deficits = [d for d in product(range(5), repeat=4) if sum(d) <= 4]
    digits = np.array([1, 9, 81, 729], dtype=np.int32)
    reps = defaultdict(list)
    counts = Counter()

    def inspect(E, h, k):
        a = np.repeat(np.arange(16), h).tolist()
        b = np.repeat(np.arange(16), k).tolist()
        edges = [(16+i, 16+j) for i, j in E]
        edges += [(i, 8+j) for i, m in enumerate(a)
                  for j, n in enumerate(b) if not m & n]
        edges += [(i, 16+j) for i, m in enumerate(a+b) for j in X if m >> j & 1]
        adj = [0]*20
        for i, j in edges:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        assert 78 <= len(edges) <= 80 and max(map(int.bit_count, adj)) <= 8
        for i, j in combinations(range(20), 2):
            edge = (adj[i] >> j) & 1
            if edge:
                assert not (adj[i] & adj[j])
            elif not (adj[i] & adj[j]):
                return
        # The quotient by equal open neighborhoods retains the whole graph
        # when each quotient vertex is weighted by its class multiplicity.
        classes = defaultdict(list)
        for i, row in enumerate(adj):
            classes[row].append(i)
        groups = list(classes.values())
        Q = nx.Graph()
        for i, g in enumerate(groups):
            Q.add_node(i, w=len(g))
        for i, j in combinations(range(len(groups)), 2):
            if adj[groups[i][0]] >> groups[j][0] & 1:
                Q.add_edge(i, j)
        if any(sum(len(groups[i]) for i in c) > 8
               for c in nx.find_cliques(nx.complement(Q))):
            return
        counts[len(edges)] += 1
        key = (len(edges), tuple(sorted((len(g), adj[g[0]].bit_count()) for g in groups)))
        if not any(nx.is_isomorphic(Q, R, node_match=lambda x,y: x["w"] == y["w"])
                   for R, _ in reps[key]):
            reps[key].append((Q, adj))

    for em in range(64):
        E = {e for i, e in enumerate(pairs) if em >> i & 1}
        if any(all(tuple(p) in E for p in combinations(t, 2)) for t in combinations(X, 3)):
            continue
        def perm_code(p):
            return sum(1 << pairs.index(tuple(sorted((p[i], p[j])))) for i,j in E)
        codes = [perm_code(p) for p in perms]
        if em != min(codes):
            continue
        aut = [p for p, code in zip(perms, codes) if code == em]
        dx = tuple(sum(i in e for e in E) for i in X)
        allowed = [m for m in masks if not any(m >> i & m >> j & 1 for i,j in E)]

        # Sort the eight masks on a side; reserve one zero for its pivot.
        words = np.array(list(combinations_with_replacement(allowed, 7)), dtype=np.uint8)
        H = np.array([(words == m).sum(axis=1) for m in masks], dtype=np.uint8).T.copy()
        H[:,0] += 1
        hit = H @ overlap
        # (side minus N(Y)) union Y is independent for every independent Y in X.
        ok = (hit[:,allowed] >= pop[allowed]).all(axis=1)
        H, hit = H[ok], hit[ok]
        cols = hit[:,[1,2,4,8]]
        keys = cols @ digits
        idx = np.argsort(keys)
        H, hit, cols, keys = H[idx], hit[idx], cols[idx], keys[idx]
        starts = np.r_[0, np.flatnonzero(np.diff(keys)) + 1, len(keys)]
        buckets = {}
        for l,r in zip(starts[:-1], starts[1:]):
            c = tuple(map(int, cols[l]))
            # Lower bound for each opposite mask's number of intersected rows.
            lb = np.maximum(pop, (bits * np.array(c, dtype=np.uint8)).max(axis=1))
            buckets[c] = (H[l:r], hit[l:r], lb)

        before = counts.copy()
        for u, (A, hitA, lb_u) in buckets.items():
            if any(tuple(u[i] for i in p) < u for p in aut):
                continue
            su = sum(u)
            for d in deficits:
                v = tuple(8 - dx[i] - u[i] - d[i] for i in X)
                if v not in buckets:
                    continue
                sv = sum(v)
                if (su,u) > (sv,v):
                    # Only use the sum symmetry here: independently
                    # canonicalizing u need not canonicalize v.
                    if su > sv:
                        continue
                # t counts A-B pairs with intersecting masks. The edge count
                # is 64 - t + su + sv + |E|, and t >= max(su,sv).
                cap = su + sv + len(E) - 14
                if cap < max(su, sv):
                    continue
                B, _, lb_v = buckets[v]
                ia = np.flatnonzero(A @ lb_v <= cap)
                ib = np.flatnonzero(B @ lb_u <= cap)
                if not len(ia) or not len(ib):
                    continue
                BT = np.ascontiguousarray(B[ib].T)
                for start in range(0, len(ia), 128):
                    ids = ia[start:start+128]
                    ts = hitA[ids] @ BT
                    for i,j in zip(*np.nonzero(ts <= cap)):
                        inspect(E, A[ids[i]], B[ib[j]])
        print("X edge mask", em, "surviving representations", dict(counts-before), flush=True)

    total = Counter()
    for (e,_), entries in sorted(reps.items()):
        for Q, adj in entries:
            total[e] += 1
            print("GRAPH", e, "blue open-neighborhood masks in hex:",
                  " ".join(format(m, "x") for m in adj))
    print("Nonisomorphic maximal graphs by blue edge count:",
          {e:total[e] for e in (78,79,80)}, flush=True)

classify()
```
