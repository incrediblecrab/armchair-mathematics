```python
from math import comb
import numpy as np

def sweep(n, p, q):
    s = (n + p - q) // 2
    B = [[comb(m, i) for i in range(m + 1)] for m in range(n + 1)]

    def K(m, t):
        e = m - (m - t) % 2
        return (1 << (m - e)) * sum(B[e][(e + t) // 2:])

    products = {c: K(c, p) * K(n - c, q) for c in range(p, n - q + 1)}
    M = max(products.values())

    def quota_table(c, w, low):
        d = n - c
        cut = w if low else n - w
        x, y = sorted((c, cut))
        T = np.zeros((c + 1, d + 1), dtype=np.int64)
        for i, wi in enumerate(B[x]):
            for j, wj in enumerate(B[y - x]):
                in_C = i if c == x else i + j
                in_prefix = i if cut == x else i + j
                for k, wk in enumerate(B[n - y]):
                    rank = i + j + k
                    if (rank <= s) != low:
                        continue
                    witness = in_prefix if low else w - (rank - in_prefix)
                    if 2 * witness >= w + (p if low else q):
                        T[in_C, rank - in_C] += wi * wj * wk

        # Independently count the same rank-capped witness without the C,D split.
        check = sum(
            wi * wj for i, wi in enumerate(B[w]) for j, wj in enumerate(B[n - w])
            if ((i + j <= s) == low)
            and 2 * (i if low else w - i) >= w + (p if low else q)
        )
        assert int(T.sum()) == check
        return T[::-1].cumsum(axis=0)[::-1].cumsum(axis=1)

    rows = {}
    for c in products:
        d = n - c
        A = range(p, n + 1, 2)
        Bsizes = range(q, n + 1, 2)
        low = np.stack([quota_table(c, a, True) for a in A])
        high = np.stack([quota_table(c, b, False) for b in Bsizes])
        la, hb = low.argmax(axis=0), high.argmax(axis=0)
        for u in range(p, c + 1):
            for v in range(d - q + 1):
                U, V = c + p - u, d - q - v
                i, j = int(la[u, v]), int(hb[U, V])
                rows[c, u, v] = (int(low[i, u, v]), int(high[j, U, V]), A[i], Bsizes[j])

    # In these odd, symmetric instances, reversing and complementing exchanges sides.
    for (c, u, v), (L, H, a, b) in rows.items():
        assert rows[n - c, q + v, u - p] == (H, L, b, a)

    scores = sorted({L + H for L, H, a, b in rows.values()}, reverse=True)
    best = scores[0]
    winners = [(c, u, v, L, H, a, b)
               for (c, u, v), (L, H, a, b) in rows.items() if L + H == best]
    print(f"(n,p,q)={(n,p,q)} s={s} triples={len(rows)}")
    print("M =", M, "optimal product block sizes =", [c for c in products if products[c] == M])
    print("best =", best, "best-M =", best - M, "winning triples =", len(winners))
    print("next distinct total =", scores[1], "next-M =", scores[1] - M)
    for c, u, v, L, H, a, b in winners[:8]:
        print("  (n,p,q,a,b,c,u,v) =", (n,p,q,a,b,c,u,v), "low =", L, "high =", H)
    print("best with both sides nonempty =", max(L + H for L, H, a, b in rows.values() if L and H))

sweep(29, 3, 3)
sweep(35, 4, 4)
```
