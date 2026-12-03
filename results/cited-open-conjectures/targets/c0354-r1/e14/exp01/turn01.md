```python
import hashlib
from collections import Counter
from itertools import product
from math import comb

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

pc = np.array([i.bit_count() for i in range(1024)], dtype=np.int16)
ranks = [np.flatnonzero(pc == k).astype(np.int32) for k in range(11)]
rank_index = np.empty(1024, dtype=np.int32)
for level in ranks:
    rank_index[level] = np.arange(len(level))

# A cell gives the counts on the two ten-point blocks and the exact middle bits.
def weight(c):
    x, m, y = c
    return comb(10, x) * comb(10, y)

def flags(c):
    x, m, y = c
    return x >= 6 and y + (m >> 1).bit_count() <= 5, x + (m & 3).bit_count() >= 7 and y <= 4

def minima(c, d):
    x, m, y = c
    X, M, Y = d
    i = max(0, x + X - 10) + (m & M).bit_count() + max(0, y + Y - 10)
    return i, 23 - x - X - y - Y - m.bit_count() - M.bit_count() + i

cells = list(product(range(11), range(8), range(11)))
B = [c for c in cells if flags(c) == (False, True)]
A = [c for c in cells if flags(c) == (True, False)]
common = sum(weight(c) for c in cells if all(flags(c)))
W = sum(map(weight, B))
assert W == sum(map(weight, A)) == 356664 and common == 867728

s, t = len(B) + len(A), len(B) + len(A) + 1
edges = [(s, i, weight(c)) for i, c in enumerate(B)]
edges += [(len(B) + j, t, weight(d)) for j, d in enumerate(A)]
cross = [(i, j) for i, c in enumerate(B) for j, d in enumerate(A) if min(minima(c, d)) < 2]
edges += [(i, len(B) + j, W + 1) for i, j in cross]
r, c, v = zip(*edges)
G = coo_matrix((v, (r, c)), shape=(t + 1, t + 1), dtype=np.int32).tocsr()
flow = maximum_flow(G, s, t)
F = flow.flow.tocsr()
support = [(i, j, int(F[i, len(B) + j])) for i, j in cross if F[i, len(B) + j] > 0]
print("common, exclusive each, cell counts B/A, conflict cell pairs, flow, support:",
      common, W, len(B), len(A), len(cross), flow.flow_value, len(support), flush=True)
if flow.flow_value != W:
    print("Raw-conflict subgraph did not saturate; a shifted-profile min-cut is still needed.")
else:
    # Each positive cell arc lifts exactly: distribute its flow uniformly over
    # raw pairs minimizing intersection in both end blocks. This relation is
    # biregular by independent block permutations. Below we also seek an
    # explicit integral lift using a sparse subgraph of these same relations.
    assert all(sum(f for i, j, f in support if i == k) == weight(b) for k, b in enumerate(B))
    assert all(sum(f for i, j, f in support if j == k) == weight(a) for k, a in enumerate(A))
    print("Exact rational lifted profile flow:", sum(f for _, _, f in support), flush=True)

    def layout(side):
        offsets, masks, off = [], [], 0
        for x, m, y in side:
            offsets.append(off)
            raw = (ranks[x][:, None] | (m << 10) | (ranks[y][None, :] << 13)).ravel()
            masks.append(raw)
            off += len(raw)
        return offsets, np.concatenate(masks)

    ob, mb = layout(B)
    oa, ma = layout(A)
    tables = {}

    def table(k, l):
        if (k, l) not in tables:
            p, q = ranks[k], ranks[l]
            ok = pc[p[:, None] & q[None, :]] == max(0, k + l - 10)
            counts = ok.sum(axis=1)
            assert counts.min() == counts.max() and counts.min() > 0
            tables[k, l] = np.nonzero(ok)[1].astype(np.int32).reshape(len(p), -1)
        return tables[k, l]

    rng = np.random.default_rng(23202)

    def sample(src, dst, os, od, copies):
        x, m, y = src
        X, M, Y = dst
        a, b = table(x, X), table(y, Y)
        nx, ny, nY = len(ranks[x]), len(ranks[y]), len(ranks[Y])
        ids = np.arange(nx * ny, dtype=np.int32)
        h, k = ids // ny, ids % ny
        for _ in range(copies):
            left = a[h, rng.integers(a.shape[1], size=len(ids), dtype=np.int32)]
            right = b[k, rng.integers(b.shape[1], size=len(ids), dtype=np.int32)]
            yield ids + os, od + left * nY + right

    def profile(raw):
        return (9 * ((raw >> 2) & ((1 << 19) - 1)) +
                3 * (2 - pc[raw & 3]) + pc[raw >> 21]).astype(np.int32)

    def pop(raw):
        return pc[raw & 1023] + pc[(raw >> 10) & 1023] + pc[raw >> 20]

    sparse = None
    for extra in (5, 7, 12):
        rows, cols = [], []
        for i, j, f in support:
            for reverse in (False, True):
                src, dst, os, od = (A[j], B[i], oa[j], ob[i]) if reverse else (B[i], A[j], ob[i], oa[j])
                copies = (extra * f + weight(src) - 1) // weight(src)
                for u, v in sample(src, dst, os, od, copies):
                    rows.append(v if reverse else u)
                    cols.append(u if reverse else v)
        rr, cc = np.concatenate(rows), np.concatenate(cols)
        del rows, cols
        new = coo_matrix((np.ones(len(rr), dtype=np.bool_), (rr, cc)), shape=(W, W)).tocsr()
        del rr, cc
        sparse = new if sparse is None else sparse.maximum(new)
        del new
        mate = maximum_bipartite_matching(sparse, perm_type="column")
        hit = int(np.count_nonzero(mate >= 0))
        print("sampled raw edges, matched:", sparse.nnz, hit, flush=True)
        if hit != W:
            continue
        assert np.array_equal(np.sort(mate), np.arange(W))
        other = ma[mate]
        I = pop(mb & other)
        O = 23 - pop(mb | other)
        assert np.all((I < 2) | (O < 2))
        pb, pa = profile(mb), profile(other)
        zb, za = pb // 9, pa // 9
        h = np.zeros(W, dtype=np.int16)
        D = h.copy()
        for bit in range(19):
            h += (((zb >> bit) & 1) + ((za >> bit) & 1) - 1).astype(np.int16)
            np.maximum(D, h, out=D)
        bad = ((D < (pb % 9) // 3 + (pa % 9) // 3) |
               (D + 19 - pop(zb) - pop(za) < pb % 3 + pa % 3))
        assert np.all(bad)
        pairs, mult = np.unique((pb.astype(np.int64) << 32) | pa.astype(np.int64),
                                return_counts=True)
        for side, ids in ((pb, pairs >> 32), (pa, pairs & 0xffffffff)):
            a, counts = np.unique(side, return_counts=True)
            assert np.array_equal(np.unique(ids), a)
            assert np.array_equal(counts, (1 + ((a % 9) // 3 == 1).astype(int)) *
                                          (1 + (a % 3 == 1).astype(int)))
        records = np.column_stack((pairs >> 32, pairs & 0xffffffff, mult)).astype("<u4")
        print("integral profile flow, nonzero arcs, multiplicities:", int(mult.sum()),
              len(pairs), dict(sorted(Counter(mult.tolist()).items())))
        print("SHA256 of sorted (B-profile,A-profile,flow):",
              hashlib.sha256(records.tobytes()).hexdigest())
        break
```
