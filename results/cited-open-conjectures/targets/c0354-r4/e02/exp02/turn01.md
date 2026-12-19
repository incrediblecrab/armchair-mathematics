```python
from math import comb
from collections import defaultdict
from functools import lru_cache
import numpy as np

n, p, q = 43, 2, 6
offsets = (-8, -2, 0, 2, 8)

def tail(m, quota):
    return sum(comb(m, k) for k in range(max(0, quota), m + 1))

products = {
    (a, b): (1 << (n-a-b)) * tail(a, (a+p)//2) * tail(b, (b+q)//2)
    for a in range(p, n-q+1, 2) for b in range(q, n-a+1, 2)
}
M = max(products.values())
splits = [s for s, v in products.items() if v == M]
print("M, maximizing active splits:", M, splits)

def histogram(P, S):
    pc = {l: j for j, l in enumerate(P)}
    sc = {n-l: j for j, l in enumerate(S)}
    cuts = sorted({0, n, *pc, *sc})
    H = np.zeros((1 << len(P), 1 << len(S)), dtype=np.int64)
    for R in range(n+1):
        states = {(0, 0, 0): 1}
        prev = 0
        for i in cuts:
            d = i-prev
            ways = [comb(d, k) for k in range(d+1)]
            nxt = defaultdict(int)
            for (c, x, y), w in states.items():
                lo, hi = max(0, R-(n-i)-c), min(d, R-c)
                for k in range(lo, hi+1):
                    u = c+k
                    xx = x | ((1 << pc[i]) if i in pc and 2*u >= i+p else 0)
                    l = n-i
                    yy = y | ((1 << sc[i]) if i in sc and 2*(l-R+u) >= l+q else 0)
                    nxt[u, xx, yy] += w*ways[k]
            states, prev = nxt, i
        assert sum(states.values()) == comb(n, R)
        for (c, x, y), w in states.items():
            assert c == R
            H[x, y] += w
    assert H.sum() == 1 << n
    return H

@lru_cache(None)
def rules(k):
    m = 1 << k
    h = m // 2
    low = ((np.arange(1 << h, dtype=np.uint32)[:, None] >>
            np.arange(h, dtype=np.uint32)) & 1).astype(bool)
    A = np.concatenate((low, ~low[:, ::-1]), axis=1)
    masks = np.arange(m)
    for j in range(k):
        v = masks[(masks & (1 << j)) == 0]
        A = A[np.all(~A[:, v] | A[:, v | (1 << j)], axis=1)]
    for row in A:
        acc = np.flatnonzero(row)
        assert np.all((acc[:, None] & acc) != 0)
    return A.astype(np.int64)

def generators(rule, lengths):
    return [tuple(l for j,l in enumerate(lengths) if x & (1 << j))
            for x in range(len(rule)) if rule[x] and
            all(not rule[x ^ (1 << j)] for j in range(len(lengths)) if x & (1 << j))]

for a, b in splits:
    P = [a+d for d in offsets if p <= a+d <= n]
    S = [b+d for d in offsets if q <= b+d <= n]
    H = histogram(P, S)
    A, B = rules(len(P)), rules(len(S))
    X, Y = np.arange(H.shape[0]), np.arange(H.shape[1])
    for j,l in enumerate(P):
        for k,s in enumerate(S):
            o = max(0, l+s-n)
            joint = (1 << (n-l-s+o)) * sum(
                comb(o,h)*tail(l-o,(l+p)//2-h)*tail(s-o,(s+q)//2-(o-h))
                for h in range(o+1))
            assert H[np.ix_((X & (1<<j)) != 0, (Y & (1<<k)) != 0)].sum() == joint

    AH, HB = A @ H, H @ B.T
    sizes = A @ HB
    pfail = np.stack([(A * ((X & (1<<j)) == 0)) @ HB for j in range(len(P))])
    sfail = np.stack([AH @ (B * ((Y & (1<<j)) == 0)).T for j in range(len(S))])
    pvar, svar = np.all(pfail > 0, axis=0), np.all(sfail > 0, axis=0)
    print("lengths:", P, S, "rules:", len(A), len(B), "nonempty histogram cells:", np.count_nonzero(H))
    for label, eligible in [
        ("overall", np.ones(sizes.shape, dtype=bool)),
        ("varying prefix only", pvar & ~svar),
        ("varying suffix only", ~pvar & svar),
        ("neither side has a universal test", pvar & svar)
    ]:
        if not eligible.any():
            print(label, "no eligible pairs")
            continue
        best = int(sizes[eligible].max())
        wins = np.argwhere(eligible & (sizes == best))
        i,j = wins[0]
        print(label, "eligible:", int(eligible.sum()), "max:", best, "deficit:", M-best,
              "ties:", len(wins))
        print("  minimal passing combinations (lengths):", generators(A[i], P), generators(B[j], S))
        print("  retained members failing each prefix / suffix:", pfail[:,i,j].tolist(), sfail[:,i,j].tolist())
```
