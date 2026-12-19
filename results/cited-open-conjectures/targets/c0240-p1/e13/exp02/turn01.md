```python
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def subsets(d):
    h = d
    while True:
        yield h
        if not h:
            return
        h = (h - 1) & d

def rotate(x, s, n):
    return ((x << s) & ((1 << n) - 1)) | (x >> (n - s))

def placements(h, blocks):
    return sum(1 << t for t, d in enumerate(blocks) if (h & d) == h)

def solve(n):
    hist = Counter()
    best_gap = matched = 0
    witness = None
    for a in range(1, 6):
        for g in range(1, (n - 11) // 2 + 1):
            D = sum(1 << j for j in (*range(a), *range(a + g, 11 + g)))
            blocks = [rotate(D, t, n) for t in range(n)]
            assert D.bit_count() == 11 and (D & blocks[1]).bit_count() == 9
            weights = Counter(placements(h, blocks) for h in subsets(D))
            assert sum(weights.values()) == 2048 and all(p & 1 for p in weights)

            for s in range(1, n // 2 + 1):
                r = (D & blocks[s]).bit_count()
                m = 2048 - (1 << r)
                L = {p: w for p, w in weights.items() if not (p & (1 << s))}
                shifted = {rotate(p, s, n): w for p, w in weights.items()}
                R = {p: w for p, w in shifted.items() if not (p & 1)}
                assert sum(L.values()) == sum(R.values()) == m

                lp, rp = np.array(list(L)), np.array(list(R))
                lw, rw = np.array(list(L.values())), np.array(list(R.values()))
                i, j = np.nonzero((lp[:, None] & rp[None, :]) == 0)
                offset = 1 + len(L)
                sink = offset + len(R)
                left = np.arange(1, offset)
                right = np.arange(offset, sink)
                rows = np.r_[np.zeros(len(L), dtype=int), 1 + i, right]
                cols = np.r_[left, offset + j, np.full(len(R), sink)]
                caps = np.r_[lw, np.full(len(i), m + 1), rw]
                C = csr_matrix((caps, (rows, cols)), shape=(sink + 1, sink + 1),
                               dtype=np.int32)
                result = maximum_flow(C, 0, sink, method="dinic")
                nu = int(result.flow_value)

                # Verify the integral matching, not just the reported flow value.
                F = result.flow[1:offset, offset:sink].tocoo()
                assert np.all(F.data >= 0)
                assert np.all((lp[F.row] & rp[F.col])[F.data > 0] == 0)
                assert np.all(np.asarray(F.sum(axis=1)).ravel() <= lw)
                assert np.all(np.asarray(F.sum(axis=0)).ravel() <= rw)
                assert int(F.data.sum()) == nu <= m
                hist[r, m - nu] += 1
                matched += nu

                if m - nu > best_gap:
                    residual = C - result.flow
                    residual.eliminate_zeros()
                    assert np.all(residual.data > 0)
                    reach = set(breadth_first_order(residual, 0, directed=True,
                                                    return_predecessors=False))
                    assert sink not in reach
                    X = {int(p) for k, p in zip(left, lp) if k in reach}
                    N = {q for q in R if any((p & q) == 0 for p in X)}
                    Y = set(R) - N
                    gap = sum(L[p] for p in X) - sum(R[q] for q in N)
                    assert gap == m - nu
                    best_gap = gap
                    witness = (a, g, s, blocks, X, Y)

    cases = sum(hist.values())
    assert cases == 5 * ((n - 11) // 2) * (n // 2)
    print("n =", n, "covers =", cases, "sum(nu) =", matched,
          "maximum deficit =", best_gap, flush=True)
    print("(overlap, deficit): count =", sorted(hist.items()), flush=True)

    if witness:
        a, g, s, blocks, X, Y = witness
        D, E = blocks[0], blocks[s]
        U = (1 << n) - 1
        Btrans = [U ^ d for d in blocks]
        family_masks = []
        for h in set(subsets(D)) | set(subsets(E)):
            S = U ^ h
            p = sum(1 << t for t, b in enumerate(Btrans) if (S & b) == b)
            common = (h & (D & E)) == h
            if common or p in X or p in Y:
                family_masks.append(p)
        assert len(family_masks) == 2048 + best_gap
        assert all(p & q for k, p in enumerate(family_masks)
                   for q in family_masks[k:])
        print("WITNESS (n,a,g,s) =", (n, a, g, s), "size =", len(family_masks))
        print("Take all common holes and all exclusive holes with these placement masks.")
        print("X (left) =", sorted(X))
        print("R minus N(X) (right) =", sorted(Y), flush=True)

for n in (23, 29):
    solve(n)
```
