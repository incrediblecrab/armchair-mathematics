```python
from math import isqrt, prod
from pathlib import Path
from tempfile import mkdtemp
import hashlib
import numpy as np

out = Path(mkdtemp(prefix="randic_cert_"))
print("Certificate directory:", out, flush=True)

S, SCALE, INF, TOP = 1000, 6000, 1 << 20, 3073
bands = [(j, j) for j in range(1, 11)] + [(11, 16)] + [
    (2**j + 1, 2**(j+1)) for j in range(4, 10)
] + [(1025, INF)]
upper = dict(bands)
assert [b for a, b in bands[:-1]] == [a-1 for a, b in bands[1:]]

# G is the least integer majorizing S*(1-sqrt(d/h))^2 for h>d.
# Independently verify leastness by squaring, without approximating a radical.
G = np.zeros((1026, TOP+1), dtype=np.int32)
for d in sorted({1, 2, 3, 4} | set(upper)):
    for h in range(d+1, TOP):
        z = S - ((isqrt(4*S*S*d*h)-S*d)//h)
        def dominates(g):
            a = S*(d+h)-h*g
            return a <= 0 or a*a <= 4*S*S*d*h
        assert dominates(z) and not dominates(z-1)
        G[d, h] = z
    G[d, TOP] = S

# For the aggregate large-layer saving:
# t^2/(5t-128) >= 512/25 since (5t-256)^2 >= 0.
# (2/sqrt(3)-1/96)*512/25 > 23 iff 2/sqrt(3) > 1741/1536.
assert 4*1536**2 > 3*1741**2

def g(d, h):
    return G[d, np.minimum(h, TOP)]

def score_layout(roles, centers, I, T, D):
    # Literal positions: P=absent, R=root, I=interior, T=terminal.
    # No special non-overlap assumption for the two boundaries.
    vectors = [I if tag == 'I' else T for tag in roles if tag in 'IT']
    shape = tuple(map(len, vectors))
    grid = iter(np.ix_(*vectors))
    pad = ('P', 0, 0)
    seq = [pad, pad]
    for tag in roles:
        if tag in 'IT':
            lo = next(grid)
            hi = np.array([upper[int(x)] for x in lo.ravel()],
                          dtype=np.int32).reshape(lo.shape)
            seq.append((tag, lo, hi))
        else:
            seq.append(('R', 1, 1))
    seq += [pad, pad]
    def quotas(j):
        tag, lo, hi = seq[j]
        if tag in 'PR':
            return (0, 0, seq[j+1][2] if tag == 'R' else 0)
        left, right = seq[j-1], seq[j+1]
        # With two interior targets, the parents of the two are disjoint
        # unless the parent layer is the root.
        p = left[2] - ((lo == 2) & (tag == 'I') & (left[0] == 'I'))
        no_inside = (lo == 2) & (tag == 'I') & (left[0] == 'I') & (right[0] == 'I')
        m = np.where(no_inside, 0, hi-1)
        f = right[2] - int(right[0] == 'I')
        return p, m, f
    def cap(j):
        h = sum(quotas(j))
        return np.minimum(D, np.where(h >= INF//2, INF, h))
    result = 0
    for pos in centers:
        j = pos+2
        tag, lo, hi = seq[j]
        if tag == 'R':
            # Root degree is the first width; total charge bound decreases
            # with its degree for fixed upper cap on the neighbors.
            result = result + 6*g(seq[j+1][1], cap(j+1))
            continue
        p, m, f = quotas(j)
        hp, hm, hf = cap(j-1), cap(j), cap(j+1)
        h = np.maximum(np.where(p > 0, hp, 0),
                       np.maximum(np.where(m > 0, hm, 0), np.where(f > 0, hf, 0)))
        # For d>=4, ignoring every reservation is a safe upper bound.
        free = np.where(hm >= 4, 6*g(4, h), -SCALE)
        sender = free
        for d in (1, 2, 3):
            gp, gm, gf = g(d, hp), g(d, hm), g(d, hf)
            for a in range(1, d+1):  # always reserve a parent, including for d=1
                for c in range(d-a+1):
                    b = d-a-c
                    feasible = (d <= hm) & (a <= p) & (b <= m) & (c <= f)
                    charge = np.where(feasible, (6//d)*(a*gp+b*gm+c*gf), -SCALE)
                    free = np.maximum(free, charge)
                    if c:
                        sender = np.maximum(sender, charge)
        ns = {'I': 2, 'T': 1, 'P': 0}[seq[j+1][0]]
        base = 2 if tag == 'I' else 1
        # Since free <= SCALE, the smallest width gives the largest net score.
        small = SCALE*base + lo*(free-SCALE) + ns*(sender-free)
        # This replacement is justified ONLY after summing over all big layers.
        result = result + np.where(lo == 1025, SCALE*(base-23), small)
    return np.broadcast_to(result, shape).astype(np.int32, copy=True)

def solve(K):
    saturated = K == 3   # this case covers every actual k>=3
    I = np.array([a for a, _ in bands if a >= 2 and (saturated or a <= K+2)],
                 dtype=np.int32)
    T = np.array([a for a, _ in bands if saturated or a <= K+1], dtype=np.int32)
    D = INF if saturated else K+2
    q = len(I)
    def score(roles, centers):
        return score_layout(roles, centers, I, T, D)
    W = score('IIIII', [2])
    E = score('IIIIT', [2, 3, 4])
    prefix = score('RIIII', [0, 1, 2])
    shorts = [score('R'+'I'*(r-1)+'T', range(r+1)) for r in range(1, 5)]

    def end_ok(b, t):
        k = b+int(t)-1
        return k >= K if saturated else k == K
    def advance(b, e):
        k = b+int(e)-2
        return min(K, k) if saturated or k <= K else None

    U0 = np.stack([E[..., [end_ok(b,t) for t in T]].max(axis=-1)
                   for b in range(K+1)])
    levels = [U0]
    for step in range(128):
        old = levels[-1]
        new = U0.copy()
        for b in range(K+1):
            for e, w in enumerate(I):
                nb = advance(b, w)
                if nb is not None:
                    np.maximum(new[b], W[..., e]+old[nb, :, :, :, e][None, ...],
                               out=new[b])
        if np.array_equal(new, old):
            break
        levels.append(new)
    else:
        raise RuntimeError(f"No stationary potential in 128 sweeps: K={K}")

    path = out / f"k{K}.npz"
    np.savez_compressed(path, I=I, T=T, U=levels[-1], W=W, E=E, prefix=prefix,
                        **{f'r{r}': s for r, s in enumerate(shorts, 1)})
    with np.load(path, allow_pickle=False) as data:
        U, W, E, prefix = (data[key] for key in ('U','W','E','prefix'))
        shorts = [data[f'r{r}'] for r in range(1,5)]

    # Verify the exported potential, not merely that the iteration stopped.
    # Enumerate width increments afresh, without using end_ok or advance.
    nend = ncont = nroot = 0
    for b in range(K+1):
        for t, w in enumerate(T.tolist()):
            total = b+w-1
            if (total >= 3 if saturated else total == K):
                assert np.all(U[b] >= E[...,t]), ('ending', K, b, w)
                nend += q**4
        for e, w in enumerate(I.tolist()):
            total = b+w-2
            if not saturated and total > K:
                continue
            after = min(total, K)
            assert np.all(U[b] >= W[...,e]+U[after,:,:,:,e][None,...]), (
                'continuation', K, b, w)
            ncont += q**4

    maxima, witnesses = [], []
    def record(values, legal, vec):
        nonlocal nroot
        assert legal.shape == values.shape
        nroot += int(np.count_nonzero(legal))
        v = np.where(legal, values, -10**8)
        idx = np.unravel_index(int(v.argmax()), v.shape)
        maxima.append(int(v[idx]))
        witnesses.append([int(a[i]) for a, i in zip(vec, idx)])
        return tuple(map(int, idx))

    for r, values in enumerate(shorts, 1):
        vec = [I]*(r-1)+[T]
        extras = sum(x-(1 if j == r-1 else 2) for j, x in enumerate(np.ix_(*vec)))
        record(values, extras >= K if saturated else extras == K, vec)
    bgrid = sum(x-2 for x in np.ix_(I,I,I,I))
    legal = np.ones(prefix.shape, dtype=bool) if saturated else bgrid <= K
    coords = np.indices(prefix.shape, sparse=True)
    idx = record(prefix + U[(np.minimum(bgrid, K), *coords)], legal, [I]*4)
    # Recover a finite optimal width word, even if a zero-weight loop is tight.
    b = min(K, int(bgrid[idx]))
    for depth in reversed(range(len(levels))):
        target = int(levels[depth][(b, *idx)])
        endings = [int(t) for j,t in enumerate(T)
                   if end_ok(b,t) and E[(*idx,j)] == target]
        if endings:
            witnesses[-1].append(endings[0])
            break
        assert depth
        for j,w in enumerate(I):
            nb = advance(b,w)
            nxt = (*idx[1:], j)
            if nb is not None and W[(*idx,j)]+levels[depth-1][(nb,*nxt)] == target:
                witnesses[-1].append(int(w))
                idx, b = nxt, nb
                break
        else:
            raise AssertionError("Bellman traceback failed")
    print("K", K, "maxima of 6000(Q-k) score by r=1,2,3,4,>=5:", maxima,
          "\n  maximizing width words (band lower endpoints):", witnesses,
          "\n  ending/continuation/root counts:", (nend,ncont,nroot),
          "extension sweeps:", len(levels)-1,
          "potential sha256:", hashlib.sha256(U.astype('<i4').tobytes()).hexdigest(),
          flush=True)

for K in (1, 2, 3):
    solve(K)
```
