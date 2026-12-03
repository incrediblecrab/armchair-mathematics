```python
from math import comb
import numpy as np

def test(m):
    q = m**3
    r = np.arange(m)
    if m in (4, 8):
        modulus = {4: 0b111, 8: 0b1011}[m]
        add = r[:, None] ^ r
        def product(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x & m:
                    x ^= modulus
            return z
        mul = np.array([[product(x, y) for y in range(m)] for x in range(m)])
    else:
        add = (r[:, None] + r) % m
        mul = (r[:, None] * r) % m
    neg = (add == 0).argmax(axis=1)

    # F = F_m[T]/(T^3-aT-b); a cubic is irreducible iff it has no root.
    cube = mul[mul[r, r], r]
    a, b = next((a, b) for a in range(m) for b in range(m)
                if np.all(cube != add[mul[a, r], b]))
    X = np.arange(q)
    d = [(X // m**i) % m for i in range(3)]
    sub = sum(m**i * add[t[:, None], neg[t]] for i, t in enumerate(d))
    h = [np.zeros((q, q), dtype=int) for _ in range(5)]
    for i in range(3):
        for j in range(3):
            h[i+j] = add[h[i+j], mul[d[i][:, None], d[j]]]
    for j in (4, 3):
        h[j-2] = add[h[j-2], mul[a, h[j]]]
        h[j-3] = add[h[j-3], mul[b, h[j]]]
    M = h[0] + m*h[1] + m*m*h[2]
    assert np.all(np.sort(M[1:], axis=1) == X)

    # pi(x) is the constant coefficient. For every target part and nonzero
    # slope difference, count solutions of (x-x')u = y-y' for every RHS.
    max_shared = 0
    for t in range(m):
        bins = M[1:, t::m] + q*np.arange(q-1)[:, None]
        counts = np.bincount(bins.ravel(), minlength=q*(q-1))
        max_shared = max(max_shared, int(counts.max()))
    assert max_shared == 1

    if m == 4:
        # Independent check on actual graph neighborhoods, without symmetry reduction.
        histograms = []
        for t in range(m):
            U = range(t, q, m)
            masks = [sum(1 << (j*q + int(sub[M[x,u], y])) for j,u in enumerate(U))
                     for x in range(q) if x % m != t for y in range(q)]
            assert all(s.bit_count() == m*m for s in masks)
            hist = [0] * (m*m+1)
            for i, s in enumerate(masks):
                for v in masks[:i]:
                    hist[(s & v).bit_count()] += 1
            assert not any(hist[2:]) and sum(hist) == comb(len(masks), 2)
            histograms.append(hist[:2])
        print("m=4: outsider pairs with 0,1 common target neighbors, by part:",
              histograms)

    # Count all safe starts for the placement (0,0),...,(m-2,0).
    safe = np.ones((q, q), dtype=bool)
    for x in range(m-1):
        safe[x::m, :] = False
        safe[X, M[x]] = False
    safe_count = int(safe.sum())
    assert safe_count == m**5 - (m-1)*m*m
    cross_replies = m*m - (m-1)*max_shared
    assert min(cross_replies, safe_count) > 0

    def adjacent(p, z):
        x, y = p
        u, v = z
        return p != z and (x % m == u % m or v == sub[M[x,u], y])

    path = []
    def extend(candidates):
        path.append(next(z for z in candidates if z not in path and
                         all(adjacent(w, z) == (i == len(path)-1)
                             for i, w in enumerate(path))))

    for t in range(m):
        if path:
            x, y = path[-1]
            extend((u, int(sub[M[x,u], y])) for u in range(t, q, m))
        else:
            path.append((0, 0))
        extend((u, v) for u in range(t, q, m) for v in range(q))
    assert len(set(path)) == 2*m
    assert all(adjacent(path[i], path[j]) == (j == i+1)
               for i in range(2*m) for j in range(i+1, 2*m))

    print(f"m={m}, (a,b)={(a,b)}, n={q*q}, part={m**5}, "
          f"entries={m*m}, max_shared={max_shared}, "
          f"safe_starts_min={safe_count}, safe_cross_replies_at_least={cross_replies}")
    print(f"c={m}, L={len(path)}, first_free_k={len(path)+1}, "
          f"slack={(len(path)+1)-3-m}, induced_path={path}")

for m in (4, 5, 7, 8):
    test(m)
```
