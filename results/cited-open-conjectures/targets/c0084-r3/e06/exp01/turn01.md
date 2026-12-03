```python
from itertools import combinations, permutations, product
import numpy as np

def test(n):
    signs = np.array([s for s in product((1, -1), repeat=n) if s.count(-1) % 2 == 0],
                     dtype=np.int8)
    perms = np.array(list(permutations(range(1, n + 1))), dtype=np.int8)
    U = (perms[:, None, :] * signs).reshape(-1, n)
    radix = (2*n + 1) ** np.arange(n, dtype=np.int64)
    keys = (U.astype(np.int64) + n) @ radix
    order = np.argsort(keys)
    U, keys = U[order], keys[order]
    size = len(U)

    L = np.zeros(size, dtype=np.int16)
    pairs = list(combinations(range(n), 2))
    for i, j in pairs:
        L += U[:, i] > U[:, j]
        L += -U[:, i] > U[:, j]

    # Right signed position swaps enumerate exactly all literal left reflection
    # images: x r = (x r x^{-1}) x. No coset maximization is applied.
    refs = [(i, j, s) for i, j in pairs for s in (1, -1)]
    N = len(refs)
    R = np.empty((N, size), dtype=np.int32)
    for h, (i, j, s) in enumerate(refs):
        a, b = U[:, i].astype(np.int64), U[:, j].astype(np.int64)
        k = keys + (s*b-a)*radix[i] + (s*a-b)*radix[j]
        R[h] = np.searchsorted(keys, k)
        assert np.array_equal(keys[R[h]], k)

    S = [refs.index((0, 1, -1))] + [refs.index((i, i+1, 1)) for i in range(n-1)]
    desc = np.zeros(size, dtype=np.int32)
    for h, r in enumerate(S):
        desc |= (L[R[r]] < L).astype(np.int32) << h
    e, w0 = int(L.argmin()), int(L.argmax())
    assert L[e] == 0 and L[w0] == N

    for m in range(2, n):
        w = R[S[m], w0]
        K = int(desc[w])
        assert L[w] == N-1 and K == (1 << n)-1-(1 << m)

        # Build I_w by the reduced-subword criterion, independently of the
        # predicted missing coset. Degrees count all reflections before filtering.
        strip = []
        u = w
        while u != e:
            r = next(r for r in S if L[R[r, u]] < L[u])
            strip.append(r)
            u = R[r, u]
        I = np.zeros(size, dtype=bool)
        I[e] = True
        for r in reversed(strip):
            I |= I[R[r]]
        d = np.zeros(size, dtype=np.int16)
        for row in R:
            d += I[row]
        zero = I & (d == L[w])
        pos = I & (d > L[w])

        # Independently find every bottom having a positive witness above it.
        has = pos.copy()
        for level in range(int(L[w])-1, -1, -1):
            ids = np.flatnonzero(I & ~has & (L == level))
            ys = R[:, ids]
            has[ids] = (has[ys] & (L[ys] == level+1)).any(axis=0)

        H = U[:, m:]
        low_in_tail = (np.abs(H) <= m).sum(axis=1)
        high_plus = (H > m).sum(axis=1)
        P = low_in_tail + 2*high_plus
        two = (low_in_tail == 0) & (high_plus == 2)
        assert np.array_equal(~I, P == 0), (n, m, "missing coset")
        assert np.array_equal(zero, (P == 1) | two), (n, m, "zero classification")
        assert np.array_equal(zero & has, two), (n, m, "witness classification")

        xs = np.flatnonzero(zero & has)
        C = desc[xs] & K
        total = np.zeros(len(xs), dtype=int)
        kept = total.copy()
        forced = total.copy()
        signature_errors = 0
        jumps = set()
        if len(xs):
            a = np.where(H[xs] > 0, H[xs], n+1).min(axis=1)
        for h, (i, j, s) in enumerate(refs):
            ys = R[h, xs]
            hit = pos[ys] & (L[ys] > L[xs])
            survives = hit & ((desc[ys] & C) == C)
            total += hit
            kept += survives
            if i < m <= j and len(xs):
                pred = U[xs, j] > 0
                # Conjugation translates this signed position swap into
                # the ordinary left swap of absolute values m and a.
                chosen = (U[xs, i] == s*m) & (U[xs, j] == a)
                forced += chosen & survives
                jumps.update((L[ys[chosen]] - L[xs[chosen]]).tolist())
                signature_errors += np.count_nonzero(hit != pred)
            else:
                signature_errors += np.count_nonzero(hit)

        if np.any(kept == 0):
            x = xs[np.flatnonzero(kept == 0)[0]]
            J = int(desc[x]) & K
            z = x
            while not pos[z]:
                z = next(v for v in R[:, z] if L[v] == L[z]+1 and has[v])
            neighbors = [(U[v].tolist(), int(d[v])) for v in R[:, x]
                         if I[v] and L[v] > L[x] and (int(desc[v]) & J) == J]
            print("COUNTEREXAMPLE", n, m, "J mask", J, "x,w,z", U[[x,w,z]].tolist(),
                  "lengths", L[[x,w,z]].tolist(), "degrees", d[[x,w,z]].tolist(),
                  "complete maximal upward list (window,degree)", neighbors, flush=True)
            return False

        full = C == K
        print("n,m", (n,m), "excluded", int((~I).sum()), "P=1", int((P==1).sum()),
              "need", len(xs), "one C-detector", int((kept==1).sum()),
              "K-maximal needing detection", int(full.sum()),
              "max blocked", int((total-kept).max()) if len(xs) else 0,
              "forced length jumps", sorted(jumps), flush=True)
        assert signature_errors == 0 and np.all(total == 4*m), (n,m,"positive labels")
        assert np.all(forced == 1) and np.all(kept[full] == 1), (n,m,"survivor")

        if n % 2 == 0 and m == n-2:
            window = tuple(range(-1, -m-1, -1)) + (n, n-1)
            x = np.flatnonzero((U == window).all(axis=1)).item()
            neighbors = [(U[v].tolist(), int(L[v]), int(d[v])) for v in R[:,x]
                         if I[v] and L[v] > L[x] and (int(desc[v]) & K) == K]
            print("SHARP x,w", U[[x,w]].tolist(), "lengths", L[[x,w]].tolist(),
                  "degrees", d[[x,w]].tolist(), "all maximal upward (window,length,degree)",
                  neighbors, flush=True)
    return True

for n in range(4, 8):
    if not test(n):
        break
```
