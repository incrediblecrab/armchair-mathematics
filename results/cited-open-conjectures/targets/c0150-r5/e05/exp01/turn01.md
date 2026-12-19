```python
from bisect import bisect_left, bisect_right
from functools import cache
from itertools import combinations
from math import sumprod
import numpy as np

P, N = 998244353, 35
parts = [[()]]
tails = [[]]
for s in range(1, N):
    row, blocks = [], []
    for k in range(1, s + 1):
        t = s - k
        start = bisect_left(parts[t], (k,)) if t else 0
        if start < len(parts[t]):
            blocks.append((k, t, start, len(row)))
            row.extend((k,) + u for u in parts[t][start:])
    assert row == sorted(set(row)) and row[-1] == (s,)
    parts.append(row)
    tails.append(blocks)

# Independent enumeration count: partition DP, then quotient ordered
# pairs of branching centers by the involution interchanging them.
p = [1] + [0] * (N - 1)
for k in range(1, N):
    for s in range(k, N):
        p[s] += p[s-k]
assert p == list(map(len, parts))

def expected(n):
    count = p[n-1] - (n-1)//2  # path plus partitions with >=3 arms
    for d in range(1, n-4):
        t = n-1-d
        ordered = sum((p[a]-1)*(p[t-a]-1) for a in range(2, t-1))
        fixed = p[t//2]-1 if t % 2 == 0 else 0
        assert (ordered + fixed) % 2 == 0
        count += (ordered + fixed)//2
    return count

def mm(a, b):
    # Eight products of canonical residues fit in signed int64.
    assert 8*(P-1)**2 + P-1 < 2**63 and a.shape[1] == b.shape[0]
    out = np.zeros((a.shape[0], b.shape[1]), dtype=np.int64)
    for k in range(0, b.shape[0], 8):
        out = (out + a[:, k:k+8] @ b[k:k+8]) % P
    return out

class Point:
    def __init__(self, q):
        self.inv = inv = np.array(
            [0] + [pow(1-pow(q, j, P), -1, P) for j in range(1, N+1)],
            dtype=np.int64)
        H = [np.array([1], dtype=np.int64)]
        for k in range(1, N):
            prev = H[-1]
            h0 = sumprod(map(int, prev), map(int, inv[1:k+1])) % P
            H.append(np.r_[h0, -prev % P])
        # F[s][i,j] is the z^(j+1) coefficient for partition i of s.
        F = self.F = [np.ones((1, 1), dtype=np.int64)]
        for s in range(1, N):
            f = np.zeros((p[s], s+1), dtype=np.int64)
            for k, t, start, off in tails[s]:
                v = F[t][start:]
                for j, h in enumerate(H[k]):
                    w = f[off:off+len(v), j:j+t+1]
                    w[:] = (w + v*h) % P
            F.append(f)
        self.single = [mm(f, inv[1:s+2, None])[:, 0]
                       for s, f in enumerate(F)]
        self.W = {}
        for b in range(2, (N-2)//2 + 1):
            shifts = np.add.outer(1+np.arange(b+1), np.arange(N-b))
            moments = mm(F[b][:-1], inv[shifts])
            for d in range(1, N-2*b):
                # Before this update column j is L(z^j G), with d-1
                # internal vertices. Updated column j is
                # L(z^(j+1))*L(G) - L(z^(j+1) G), the final-edge weight.
                # It is also the shifted moment for one more internal vertex.
                moments = (moments[:, :1]*inv[1:moments.shape[1]]
                           - moments[:, 1:]) % P
                self.W[b, d] = moments

    def value(self, rec):
        d, A, B = rec
        a, b = sum(A), sum(B)
        i = bisect_left(parts[a], A)
        assert parts[a][i] == A
        if not d:
            return int(self.single[a][i])
        j = bisect_left(parts[b], B)
        assert parts[b][j] == B
        return sumprod(map(int, self.F[a][i]),
                       map(int, self.W[b, d][j, :a+1])) % P

first, second = Point(3), Point(9)

def forest_check(point, edges):
    n = len(edges)+1
    total = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for k, (v, w) in enumerate(edges):
            if mask >> k & 1:
                parent[root(v)] = root(w)
        sizes = {}
        for v in range(n):
            r = root(v)
            sizes[r] = sizes.get(r, 0) + 1
        term = (-1)**mask.bit_count()
        for size in sizes.values():
            term = term * int(point.inv[size]) % P
        total += term
    return total % P

for rec, edges in [
    ((0, (6,), ()), [(i, i+1) for i in range(6)]),
    ((0, (1,1,1,3), ()), [(0,1),(0,2),(0,3),(0,4),(4,5),(5,6)]),
    ((1, (1,2), (1,1)), [(0,1),(0,2),(0,3),(3,4),(1,5),(1,6)]),
    ((2, (1,1), (1,1)), [(0,1),(1,2),(0,3),(0,4),(2,5),(2,6)]),
]:
    for pt in (first, second):
        assert pt.value(rec) == forest_check(pt, edges)

@cache
def triangle(m):
    return np.triu_indices(m)

def screen(n):
    s = n-1
    singles = [i for i, A in enumerate(parts[s]) if len(A) != 2]
    values = [first.single[s][singles].astype(np.uint32)]
    blocks = [(0, s, 0)]
    ends = [len(singles)]
    for b in range(2, (n-2)//2 + 1):
        for a in range(b, n-1-b):
            d = n-1-a-b
            matrix = mm(first.F[a][:-1], first.W[b,d][:, :a+1].T)
            v = matrix[triangle(p[b]-1)] if a == b else matrix.ravel()
            values.append(v.astype(np.uint32))
            blocks.append((d, a, b))
            ends.append(ends[-1] + len(v))
    allv = np.concatenate(values)
    assert len(allv) == ends[-1] == expected(n)
    del values

    def record(index):
        block = bisect_right(ends, index)
        k = index - (ends[block-1] if block else 0)
        d, a, b = blocks[block]
        if d == 0:
            return (0, parts[a][singles[k]], ())
        if a == b:
            rows, cols = triangle(p[b]-1)
            i, j = int(rows[k]), int(cols[k])
        else:
            i, j = divmod(k, p[b]-1)
        return (d, parts[a][i], parts[b][j])

    order = np.argsort(allv, kind="stable")
    sortedv = allv[order]
    repeated = np.flatnonzero(sortedv[1:] == sortedv[:-1])
    distinct_pairs, tied_pairs3 = len(order), 0
    survivors, example = [], None
    if len(repeated):
        for run in np.split(repeated, np.flatnonzero(np.diff(repeated) != 1)+1):
            ids = order[run[0]:run[-1]+2]
            r3 = int(sortedv[run[0]])
            tied_pairs3 += len(ids)*(len(ids)-1)//2
            buckets = {}
            for ix in ids:
                rec = record(int(ix))
                assert first.value(rec) == r3
                r9 = second.value(rec)
                buckets.setdefault(r9, []).append(rec)
            distinct_pairs -= len(ids)-len(buckets)
            if example is None and len(buckets) > 1:
                example = (n, r3, [(v[0], k) for k,v in list(buckets.items())[:2]])
            for r9, records in buckets.items():
                for x,y in combinations(records, 2):
                    survivors.append((n, r3, r9, x, y))
    return (n, len(order), len(order)-len(repeated), tied_pairs3, distinct_pairs), example, survivors

print("n trees distinct_q3 unordered_q3_ties distinct_residue_pairs", flush=True)
sample = None
rows = []
for n in range(21, 36):
    row, ex, hits = screen(n)
    rows.append(row)
    print(*row, flush=True)
    if sample is None and ex is not None:
        sample = ex
        print("first split tie (n, q3, [(record, q9), ...]):", sample, flush=True)
    if hits:
        print("TWO-POINT SURVIVORS (n, q3, q9, (d,A,B), (d,A,B)):", hits, flush=True)
        break
print("totals: trees, same-order unordered comparisons, q3 tied pairs, distinct within-order residue pairs:",
      sum(r[1] for r in rows), sum(r[1]*(r[1]-1)//2 for r in rows),
      sum(r[3] for r in rows), sum(r[4] for r in rows), flush=True)
```
