```python
from collections import Counter
from itertools import combinations, product
from math import comb
import networkx as nx
import numpy as np

def path_benchmark():
    # The connected P4-free graphs are the stars (including K1) and K3.
    parts = [(h, [(0, j) for j in range(1, h)]) for h in range(1, 12)]
    parts.append((3, [(0, 1), (0, 2), (1, 2)]))

    def graphs(rem, lo, edges):
        if rem == 0:
            yield edges
        for t in range(lo, len(parts)):
            h, es = parts[t]
            if h <= rem:
                off = 11 - rem
                yield from graphs(rem-h, t, edges + [(off+i, off+j) for i, j in es])

    def has_p4(adj):
        for b in range(11):
            for c in adj[b]:
                left, right = adj[b] - {c}, adj[c] - {b}
                if left and right and len(left | right) >= 2:
                    return True
        return False

    hist = Counter()
    for edges in graphs(11, 0, []):
        adj = [set() for _ in range(11)]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        assert not has_p4(adj)
        for i, j in combinations(range(11), 2):
            if j in adj[i]:
                continue
            adj[i].add(j)
            adj[j].add(i)
            ok = has_p4(adj)
            adj[i].remove(j)
            adj[j].remove(i)
            if not ok:
                break
        else:
            hist[len(edges)] += 1
    print("P4-saturated on 11, isomorphism classes by size:", sorted(hist.items()))
    return min(hist)

def compositions(total, k):
    if k == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i, k-1):
                yield (i,) + rest

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

pairs = [(i, j) for i in range(6) for j in range(i, 6)]
index = {pair: t for t, pair in enumerate(pairs)}
bits = np.array([1 << t for t in range(21)], dtype=np.int32)
radix = np.array([16**i for i in range(6)], dtype=np.int32)
quotients = [g for g in nx.graph_atlas_g() if len(g) == 6]
assert len(quotients) == 156

# Ordered path classes up to reversal. Repeated classes still represent
# distinct vertices; the occupancy test below enforces this.
paths = [p for p in product(range(6), repeat=4) if p <= p[::-1]]
pc = np.array([[p.count(i) for i in range(6)] for p in paths], dtype=np.int16)
pe = np.zeros((len(paths), 21), dtype=np.int16)
for r, p in enumerate(paths):
    for a, b in zip(p, p[1:]):
        pe[r, index[min(a,b), max(a,b)]] += 1

def search(s, sat11):
    n = s + 11
    W = 1 + np.array(list(compositions(n-6, 6)), dtype=np.int16)
    N = len(W)
    U = np.array(list(compositions(s+4, 6)), dtype=np.int16)
    U = U[np.argsort(U @ radix)]
    codes = U @ radix
    thresholds = [[pack(W[:,i] >= h) for h in range(s+5)] for i in range(6)]
    fits = []
    for u in U:
        mask = (1 << N) - 1
        for i, h in enumerate(u):
            mask &= thresholds[i][h]
        fits.append(mask)

    # Enumerate center multiplicities and paths. req counts the actual
    # required edges of each class-pair type, not just distinct types.
    once, multiple, occupancy = [], [], []
    for c in compositions(s, 6):
        req = pe.copy()
        for t, (i, j) in enumerate(pairs):
            if i == j:
                req[:,t] += comb(c[i], 2) + c[i]*pc[:,i]
            else:
                req[:,t] += c[i]*c[j] + c[i]*pc[:,j] + c[j]*pc[:,i]
        assert np.all(req.sum(axis=1) == comb(s,2) + 4*s + 3)
        once.append((req > 0) @ bits)
        multiple.append((req > 1) @ bits)
        occupancy.append(np.searchsorted(codes, (pc + c) @ radix))
    once, multiple, occupancy = map(np.concatenate, (once, multiple, occupancy))

    mult = [W[:,i]*(W[:,i]-1)//2 if i == j else W[:,i]*W[:,j] for i,j in pairs]
    cutoff = comb(11,2) - sat11 + 1
    stats = Counter()
    best = None

    def unpack(mask):
        data = np.frombuffer(mask.to_bytes((N+7)//8, "little"), dtype=np.uint8)
        return np.unpackbits(data, bitorder="little")[:N].astype(bool)

    for g in quotients:
        universal = [i for i in range(6) if g.degree(i) == 5]
        cross = [t for t,(i,j) in enumerate(pairs) if i != j and not g.has_edge(i,j)]
        for p in range(-1, 6):
            stats["raw"] += N
            if any(i != p for i in universal):
                continue
            holes = cross + ([index[p,p]] if p >= 0 else [])
            m = sum((mult[t] for t in holes), np.zeros(N, dtype=np.int16))
            eligible = m >= cutoff
            if universal:
                eligible &= W[:,p] >= 2
            budget = pack(eligible)
            stats["no_universal_and_below_join"] += budget.bit_count()
            if not budget:
                continue

            absent = sum(1 << t for t in holes)
            defect = once & absent
            # Zero defects: original witness. One required edge absent:
            # witness after adding a representative of that missing type.
            keep = ((defect & (defect-1)) == 0) & ((defect & multiple) == 0)
            d, u = defect[keep], occupancy[keep]

            def covered(defect_mask):
                result = 0
                for h in np.unique(u[d == defect_mask]):
                    result |= fits[h]
                return result

            free = budget & ~covered(0)
            stats["also_copy_free"] += free.bit_count()
            if not free:
                continue
            perfect, one_failure = free, 0
            failed_edges = np.zeros(N, dtype=np.int16)
            failed_types = []
            for t in holes:
                bad = free & ~covered(1 << t)
                i, j = pairs[t]
                if i == j:
                    bad &= thresholds[i][2]
                failed_types.append((t, bad))
                one_failure = (one_failure & ~bad) | (perfect & bad)
                perfect &= ~bad
                if bad:
                    failed_edges += mult[t] * unpack(bad)

            rows = np.flatnonzero(unpack(free))
            assert np.count_nonzero(failed_edges[rows] == 0) == perfect.bit_count()
            stats["saturated"] += perfect.bit_count()
            stats["exactly_one_failed_type"] += one_failure.bit_count()
            stats["exactly_one_failed_edge"] += int(np.count_nonzero(failed_edges[rows] == 1))
            a = int(rows[np.argmin(failed_edges[rows])])
            gap = int(failed_edges[a])
            if best is None or gap < best["failed_individual_additions"]:
                best = dict(failed_individual_additions=gap,
                            quotient_edges=sorted(tuple(sorted(e)) for e in g.edges()),
                            sizes=W[a].tolist(), independent_class=None if p < 0 else p,
                            host_edges=comb(n,2)-int(m[a]),
                            failed_types=[(pairs[t], int(mult[t][a])) for t,bad in failed_types
                                          if (bad >> a) & 1])
    print("s,n,join:", s, n, comb(s,2)+11*s+sat11, dict(stats), flush=True)
    print("Closest copy-free assignment:", best, flush=True)

sat11 = path_benchmark()
assert sat11 == 7
for s in (4, 5):
    search(s, sat11)
```
