```python
import itertools
from collections import Counter
import numpy as np

def experiment(n, k, expected):
    C = 2 * np.eye(n, dtype=np.int64)
    for i, j in [(i, i+1) for i in range(1, n-1)] + [(3, n)]:
        C[i-1, j-1] = C[j-1, i-1] = -1
    I = np.eye(n, dtype=np.int64)
    rho = np.ones(n, dtype=np.int64)
    simples = [I - np.outer(e, e @ C) for e in I]
    def word(s):
        m = I.copy()
        for i in s:
            m = m @ simples[int(i)-1]
        return m
    def longest(J):
        m = I.copy()
        while True:
            v = rho @ m
            i = next((i for i in J if v[i-1] > 0), None)
            if i is None:
                return m
            m = m @ simples[i-1]
    pool = {tuple(e) for e in I}
    queue = list(pool)
    for t in queue:
        b = np.array(t)
        for i, a in enumerate(C @ b):
            r = b.copy()
            r[i] -= a
            u = tuple(r)
            if u not in pool:
                queue.append(u)
                pool.add(u)
    B = np.array(sorted(b for b in pool if min(b) >= 0))
    assert len(B) == expected and len(pool) == 2*expected
    T = I - B[:, :, None] * (B @ C)[:, None, :]
    trho = rho @ T
    def length(v):
        return np.sum((v @ B.T) < 0, axis=-1)
    def strip(v):
        v = v.copy()
        out = []
        while np.any(v < 0):
            i = int(np.flatnonzero(v < 0)[0])
            out.append(i)
            v -= v[i] * C[i]
        assert np.array_equal(v, rho)
        return out
    def under(v, strips):
        a = v.copy()
        for i in strips:
            a -= np.minimum(a[..., i:i+1], 0) * C[i]
        return np.all(a == rho, axis=-1)
    def digits(v):
        return ''.join(str(int(i)) for i in v)
    S = tuple(range(1, n+1))
    om = longest(S)
    if n == 6:
        J = (2, 4, 5, 6)
        X, Y, U = [om @ word(s) for s in ("13254363243", "1254363243", "13")]
    else:
        J = tuple(i for i in S if i != 7)
        X = longest(J)
        Y, U = word("7") @ X, word("7") @ om
    ustr = strip(rho @ U)
    L = len(ustr)
    dx0, dy0 = [int(under(trho @ m, ustr).sum()) for m in (X, Y)]
    print(f"E{n} lengths(X,Y,U)={tuple(int(length(rho @ m)) for m in (X,Y,U))}, calibration d_U(X,Y)={(dx0,dy0)}")
    assert (dx0,dy0) == (L,L+1)
    seen = set()
    for letters in itertools.product(J, repeat=k):
        H = word(letters)
        key = H.tobytes()
        if key in seen or length(rho @ H) != k:
            continue
        seen.add(key)
        h = digits(letters)
        x, w, yh = X @ H, U @ H, Y @ H
        xv, wv = rho @ x, rho @ w
        ws = strip(wv)
        lw, lx = len(ws), int(length(xv))
        assert L-lw == k and length(rho @ X)-lx == k and under(xv, ws)
        K = np.flatnonzero((xv < 0) & (wv < 0))
        v = trho @ x
        below = under(v, ws)
        old = under(v, ustr)
        assert np.all(~below | old)
        dx, rx = int(below.sum()), int((old & ~below).sum())
        assert dx-lw == k-rx
        gaps = length(v) - lx
        up = np.flatnonzero(below & (gaps > 0))
        m_up = T[up] @ x
        end2 = trho @ m_up
        d = under(end2, ws).sum(axis=-1)
        ok = (v[up][:, K] < 0).all(axis=1)
        good = np.flatnonzero(ok)
        bad = np.flatnonzero(ok & (d > lw))
        assert np.all(d >= lw)
        y_in = bool(under(xv, strip(rho @ Y)) and under(rho @ Y, ws))
        y_below = under(trho @ Y, ws)
        ry = int((under(trho @ Y, ustr) & ~y_below).sum())
        yh_index = np.flatnonzero(np.all(m_up == yh, axis=(1,2)))
        assert len(yh_index) == 1
        jh = int(yh_index[0])
        def record(j):
            return (digits(B[up[j]]), int(gaps[up[j]]), int(d[j]))
        profile = dict(sorted(Counter(int(d[j]) for j in good).items()))
        print(f"h={h} K={digits(K+1)} Lw={lw} R(x,Y)={(rx,ry)} Y_in={int(y_in)} d(x)={dx} elig_degree_hist={profile} Yh(eligible,degree)={(bool(ok[jh]),int(d[jh]))} positive_example={record(bad[0]) if len(bad) else None}")
        if dx == lw and not len(bad):
            interior = np.flatnonzero(d > lw)
            print("  no eligible detector; all eligible (left root,gap,degree):", [record(j) for j in good])
            print("  interior witnesses:", [record(j) for j in interior], "Y degree if in interval:", int(y_below.sum()) if y_in else None)
    print(f"E{n}: {len(seen)} distinct length-{k} cuts")

experiment(6, 3, 36)
experiment(8, 1, 120)
```
