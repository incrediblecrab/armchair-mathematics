```python
# The log gives 80 pairs for D9/omit-3, not 252. Resolve the scope by
# checking every standard maximal signed-subset quotient in D9.
import itertools
from collections import Counter
import numpy as np

n = 9
rho = np.arange(n, 0, -1, dtype=np.int16)
eye = np.eye(n, dtype=np.int16)
R = np.array([eye[i] + sign*eye[j]
              for i in range(n) for j in range(i+1, n) for sign in (-1, 1)])

def labels(a):
    i, j = np.flatnonzero(a)
    return (int(i+1), int(j+1), '-' if a[i]*a[j] < 0 else '+')

def step(v, i):
    z = v.copy()
    j = min(i, n-2)
    sg = -1 if i == n-1 else 1
    z[..., j], z[..., j+1] = sg*v[..., j+1], sg*v[..., j]
    return z

def pair(v, i):
    j = min(i, n-2)
    return v[..., j] + (1 if i == n-1 else -1)*v[..., j+1]

def desc(v):
    return np.concatenate((v[..., :-1] < v[..., 1:],
                           (v[..., -2]+v[..., -1] < 0)[..., None]), axis=-1)

def apply(g, v):
    return v[..., n-np.abs(g)]*np.sign(g)

def inv(g):
    v = np.empty_like(g)
    v[n-np.abs(g)] = np.sign(g)*rho
    return v

def word(g):
    w = []
    while np.any(desc(g)):
        i = int(np.flatnonzero(desc(g))[0])
        w.append(i)
        g = step(g, i)
    assert np.array_equal(g, rho)
    return w

def maxword(H):
    v = rho
    ops = []
    while True:
        i = next((i for i in H if pair(v, i) > 0), None)
        if i is None:
            return ops
        v = step(v, i)
        ops.append(i)

def maximize(B, ops):
    b = B.copy()
    h = np.tile(rho, (len(B), 1))
    for i in ops:
        ix = pair(b, i) > 0
        if ix.any():
            b[ix] = step(b[ix], i)
            h[ix] = step(h[ix], i)
    return b, h

def reflect(v):
    return v - (v@R.T)[..., :, None]*R

def below(B, w):
    B = np.atleast_2d(B).copy()
    for i in w:
        ix = pair(B, i) < 0
        B[ix] = step(B[ix], i)
    return np.all(B == rho, axis=1)

def degree(v, w):
    return int(below(reflect(v), w).sum())

def direct(b, u, z, Hops, K):
    X, W = inv(b), inv(u)
    Z = inv(maximize(z[None, :], Hops)[0][0])
    ww = word(W)
    assert below(X, word(Z))[0] and below(Z, ww)[0]
    assert degree(X, ww) == len(ww) < degree(Z, ww)
    assert np.array_equal(K, desc(inv(X)) & desc(inv(W)))
    ys = reflect(X)
    candidates = below(ys, ww) & (ys@rho < X@rho)
    eligible = [(labels(R[j]), degree(ys[j], ww))
                for j in np.flatnonzero(candidates)
                if np.all(desc(inv(ys[j]))[K])]
    return dict(X=X.tolist(), Z=Z.tolist(), W=W.tolist(),
                K=(np.flatnonzero(K)+1).tolist(), L=len(ww), dX=degree(X, ww),
                dZ=degree(Z, ww), eligible=eligible)

def bits(rows):
    return [int.from_bytes(b, 'little')
            for b in np.packbits(rows, axis=1, bitorder='little')]

def search(omit):
    D = [i for i in range(n) if i != omit]
    f = np.zeros_like(rho)
    if omit < n-2:
        f[:omit+1] = 1
    else:
        f[:] = 1
        if omit == n-2:
            f[-1] = -1
    assert [i for i in range(n) if pair(f, i) == 0] == D

    p0 = rho
    for i in maxword(D):
        p0 = step(p0, i)
    offset = len(word(p0))
    orbit, lifts, par = [f], [p0], [None]
    index = {f.tobytes(): 0}
    for c, v in enumerate(orbit):
        for i in range(n):
            if pair(v, i) <= 0:
                continue
            y = step(v, i)
            k = y.tobytes()
            if k not in index:
                index[k] = len(orbit)
                orbit.append(y)
                lifts.append(step(lifts[c], i))
                par.append((c, i))
    F, U = np.array(orbit), np.array(lifts)
    N = len(F)
    assert all(np.array_equal(apply(g, f), v) for g, v in zip(U, F))
    Ls = (U@R.T < 0).sum(axis=1)
    def lookup(B):
        return np.fromiter((index[v.tobytes()] for v in B), dtype=np.int32, count=len(B))
    S = np.array([lookup(step(F, i)) for i in range(n)])
    neigh = np.column_stack([lookup(F-(F@a)[:, None]*a) for a in R])
    mask = np.zeros((N, N), bool)
    mask[np.arange(N)[:, None], neigh] = True
    np.fill_diagonal(mask, False)
    assert np.all(mask.sum(axis=1) == len(R)-offset)
    nb = bits(mask)
    del mask
    down = np.zeros((N, N), bool)
    down[0, 0] = True
    for c, (v, i) in enumerate(par[1:], 1):
        assert Ls[v]+1 == Ls[c]
        down[c] = down[v] | down[v, S[i]]
    downbits = bits(down)

    rs = {}
    for k in range(3):
        for rw in itertools.product(D, repeat=k):
            v = rho
            for i in reversed(rw):
                v = step(v, i)
            rs.setdefault(v.tobytes(), (rw, v))
    rw = [x[0] for x in rs.values()]
    rv = np.array([x[1] for x in rs.values()])
    assert rw[0] == ()
    hops = {}
    hist = [Counter(), Counter()]
    bare = Counter()
    lost = [0, 0]
    total = 0
    sample = None
    for top, row in enumerate(down):
        ids = np.flatnonzero(row)
        ideal = downbits[top]
        L = int(Ls[top])
        deg = np.full(N, -1, dtype=np.int16)
        deg[ids] = np.fromiter((offset+(nb[c]&ideal).bit_count() for c in ids),
                               dtype=np.int16, count=len(ids))
        assert np.all(deg[ids] >= L) and deg[top] == L
        positive = np.flatnonzero(deg > L)
        if not len(positive):
            continue
        union = 0
        for c in positive:
            union |= downbits[c]
        decisive = [c for c in np.flatnonzero(deg == L) if (union >> int(c)) & 1]
        if not decisive:
            continue
        u = U[top]
        Hu = desc(u)
        H = tuple(np.flatnonzero(Hu))
        if H not in hops:
            hops[H] = maxword(H)
        for c in decisive:
            total += 1
            p = U[c]
            js = np.flatnonzero(deg[neigh[c]] > L)
            P = R[js]
            oldY = p-(P@p)[:, None]*P
            oldup = oldY@rho < p@rho
            old = oldup & np.all(oldY == U[neigh[c, js]], axis=1)
            assert old.any()
            pr = apply(p, rv)
            ys = pr[:, None, :] - (pr@P.T)[:, :, None]*P
            for mode in (0, 1):
                if mode:
                    b, h = maximize(pr, hops[H])
                    Y = np.take_along_axis(ys, (n-np.abs(h))[:, None, :],
                                           axis=2)*np.sign(h)[:, None, :]
                    assert np.all(desc(b)[:, H])
                else:
                    b, Y = pr, ys
                K = desc(b) & Hu
                up = Y@rho < (b@rho)[:, None]
                live = up & np.all(~K[:, None, :] | desc(Y), axis=-1)
                cnt = live.sum(axis=1)
                kept = (live & old).any(axis=1)
                hist[mode].update(cnt.tolist())
                lost[mode] += int((~kept).sum())
                if not mode:
                    bare[int(cnt[0]), bool(kept[0])] += 1
                zero = np.flatnonzero(cnt == 0)
                if len(zero) or sample is None:
                    j = int(zero[0]) if len(zero) else 0
                    z = oldY[np.flatnonzero(old)[0]]
                    cert = direct(b[j], u, z, hops[H], K[j])
                    assert sum(d > L for a,d in cert['eligible']) == cnt[j]
                    if len(zero):
                        print("COUNTEREXAMPLE omit", omit+1, "r", rw[j], "mode", mode,
                              "signed weight convention g*(9,8,...,1)", cert, flush=True)
                        return None
                    sample = cert
    print("D9 omit", omit+1, "cosets", N, "old decisive", total, "r choices", len(rv),
          "bare (new survivors,any old retained)", dict(bare),
          "identity-h histogram", dict(sorted(hist[0].items())),
          "maximum-h histogram", dict(sorted(hist[1].items())),
          "all old lost by mode", lost, flush=True)
    if sample:
        print("sample direct certificate: base/top degrees and eligible left labels (i,j,+/-):",
              sample['dX'], sample['dZ'], sample['eligible'], flush=True)
    return total, sum(hist[0].values())+sum(hist[1].values())

out = []
for k in (3, 2, 4, 5, 6, 7, 1, 8, 9):
    result = search(k-1)
    if result is None:
        break
    out.append(result)
else:
    print("D9 all standard maximal parabolics, old pairs and transformed trials:",
          tuple(map(sum, zip(*out))), flush=True)
```
