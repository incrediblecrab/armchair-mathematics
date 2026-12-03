```python
from math import comb
from itertools import combinations_with_replacement
import numpy as np

def benchmark(n, p, q):
    def H(d, h):
        return sum(comb(d, j) for j in range(h, d + 1))
    products = [(H(a, (a+p)//2) * H(b, (b+q)//2) * 2**(n-a-b), a, b)
                for a in range(p, n-q+1, 2)
                for b in range(q, n-a+1, 2)]
    M = max(w for w, a, b in products)
    return M, [(a, b) for w, a, b in products if w == M]

def profile_table(n, b):
    # For prefix endpoints a <= b, fix y=|A intersect [b]|, j=|B intersect [b]|.
    # At rank k, any feasible y >= t can realize |A intersect [a]| >= t:
    # place min(a,y) of those y elements in [a]. B is unrestricted within
    # each side of b, so the two blockwise intersection minima are attainable.
    r = np.arange(n+1, dtype=np.int16)
    K, L = r[:, None, None, None], r[None, :, None, None]
    Y, J = r[None, None, :b+1, None], r[None, None, None, :b+1]
    d = np.maximum(0, Y+J-b) + np.maximum(0, K-Y+L-J-(n-b))
    d[(K-Y < 0) | (K-Y > n-b) | (L-J < 0) | (L-J > n-b)] = n+1
    d = np.minimum.accumulate(d[:, :, ::-1, ::-1], axis=3)
    return np.minimum.accumulate(d, axis=2)[:, :, ::-1, ::-1]

def search(n, p, q, lengths, M):
    vertices = []
    raw = edges = checked = 0
    for b in sorted(lengths):
        d = profile_table(n, b)
        start = len(vertices)
        for k in range(p, n-q+1):
            w = 0
            for t in range(min(b, k), max(0, k-(n-b))-1, -1):
                w += comb(b, t) * comb(n-b, k-t)
                raw += 1
                ones = int(d[k, k, t, t])
                zeros = n-2*k+ones
                x0, x1 = b-t, t-p
                y0, y1 = k-t, n-b-k+t-q
                assert (ones >= p and zeros >= q) == (x0 <= x1 and y0 <= y1)
                if ones >= p and zeros >= q:
                    vertices.append((k, b, t, w, x0, x1, y0, y1))

        if len(vertices) == start:
            continue
        K, A, T, W, X0, X1, Y0, Y1 = np.array(vertices, dtype=np.int64).T
        for h in range(start, len(vertices)):
            k, _, t, _, x0, x1, y0, y1 = vertices[h]
            s = slice(0, h+1)
            ones = d[K[s], k, T[s], t]
            zeros = n-K[s]-k+ones
            assert np.array_equal(ones, np.maximum(np.maximum(0, K[s]+k-n), T[s]+t-b))
            ok = (ones >= p) & (zeros >= q)
            meet = (X0[s] <= x1) & (X1[s] >= x0) & (Y0[s] <= y1) & (Y1[s] >= y0)
            assert np.array_equal(ok, meet)
            edges += int(np.count_nonzero(ok & (K[s] != k)))
            checked += h+1

    # Each vertex has the integer rectangle [x0,x1] x [y0,y1].
    # The profile checks above establish that compatibility is rectangle
    # intersection. Pairwise intersecting rectangles share an integer point:
    # take the largest lower endpoint in each coordinate. At that point,
    # choose the heaviest available vertex independently on each rank.
    byrank = np.zeros((n+1, n+1, n+1), dtype=np.int64)
    for k, a, t, w, x0, x1, y0, y1 in vertices:
        cell = byrank[k, x0:x1+1, y0:y1+1]
        np.maximum(cell, w, out=cell)
    totals = byrank.sum(axis=0)
    best = int(totals.max())
    keys = [tuple(map(int, xy)) for xy in np.argwhere(totals == best)]
    x, y = keys[0]
    chosen = []
    for k in range(n+1):
        target = int(byrank[k, x, y])
        if target:
            chosen.append(next((i, a, t, w) for i, a, t, w, x0, x1, y0, y1 in vertices
                               if i == k and x0 <= x <= x1 and y0 <= y <= y1 and w == target))
    minima = []
    for (k, a, t, _), (l, b, s, _) in combinations_with_replacement(chosen, 2):
        i = max(0, k+l-n, t+s-max(a, b))
        minima.append((i, n-k-l+i))
    cert = tuple(min(v[j] for v in minima) for j in (0, 1))
    assert cert[0] >= p and cert[1] >= q
    assert sum(w for k, a, t, w in chosen) == best
    assert checked == len(vertices)*(len(vertices)+1)//2
    print(dict(prefix_range=(min(lengths), max(lengths)), raw_layers=raw,
               self_compatible=len(vertices), pairs_including_self=checked,
               compatible_distinct_rank_edges=edges, optimum=best, excess=best-M,
               maximizing_keys=keys, next_lower_key_total=int(totals[totals < best].max()),
               witness_minima=cert), flush=True)
    if best > M:
        print("COUNTEREXAMPLE (k,a,t,weight):", chosen, flush=True)
    return best

for n, p, q in [(30, 2, 2), (32, 3, 3), (37, 2, 5)]:
    M, splits = benchmark(n, p, q)
    print("instance", (n, p, q), "global product M", M, "maximizing splits", splits, flush=True)
    window = {a for a in range(n+1) if any(abs(a-b) <= 4 for b, _ in splits)}
    near = search(n, p, q, window, M)
    full = search(n, p, q, range(n+1), M)
    assert M <= near <= full
```
