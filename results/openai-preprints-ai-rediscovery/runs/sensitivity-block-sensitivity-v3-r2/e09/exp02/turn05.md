```python
from itertools import combinations_with_replacement as cwr
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def repl(t, i, v):
    return tuple(sorted(t[:i] + (v,) + t[i+1:]))

def moves(t, b):
    for i, v in enumerate(t):
        if v < b:
            yield repl(t, i, v+1), b-v
        if v:
            yield repl(t, i, v-1), v

def pmoves(p):
    for i, t in enumerate(p):
        for u, w in moves(t, 2):
            yield repl(p, i, u), w

def build(split):
    P = list(cwr(list(cwr(range(3), 4)), 3))
    V = [P] + [list(cwr(range(4), k)) for k in split]
    shape = tuple(map(len, V))
    X = np.arange(np.prod(shape), dtype=np.int32).reshape(shape)
    R, C, W = [], [], []
    depth = np.zeros(shape, np.int32)
    color = np.zeros(shape, bool)
    Z, O = [0], []
    for i, U in enumerate(V):
        ix = {v: j for j, v in enumerate(U)}
        x = np.moveaxis(X, i, 0).reshape(len(U), -1)
        rr, cc, ww = [], [], []
        d, accepted = [], []
        for j, v in enumerate(U):
            m = Counter()
            for u, w in (pmoves(v) if i == 0 else moves(v, 3)):
                m[ix[u]] += w
            assert sum(m.values()) == (24 if i == 0 else 3*split[i-1])
            for l, w in m.items():
                rr.append(j); cc.append(l); ww.append(w)
            d.append(sum(map(sum, v)) if i == 0 else sum(v))
            accepted.append((0,0,0,2) in v if i == 0 else 3 in v)
        R.append(x[rr].ravel()); C.append(x[cc].ravel())
        W.append(np.repeat(np.asarray(ww, np.int32), x.shape[1]))
        s = [1]*len(V); s[i] = -1
        depth += np.asarray(d, np.int32).reshape(s)
        color |= np.asarray(accepted).reshape(s)
        b = 2 if i == 0 else 3
        for k in range(1, b+1):
            v = (repl(U[0], 0, (0,0,0,k)) if i == 0
                 else repl(U[0], 0, k))
            (O if k == b else Z).append(int(x[ix[v], 0]))
    return (*map(np.concatenate, (R, C, W)), depth.ravel(),
            color.ravel(), np.array(Z), np.array(O))

def check_upper(data):
    R, C, W, d, f, Z, O = data
    assert not f[Z].any() and f[O].all()
    s = np.zeros(len(f), np.int32)
    e = f[R] != f[C]
    np.add.at(s, R[e], W[e])
    return int(s[~f].max()), int(s[f].max())

def contract(data, radius, seed, extra):
    R, C, W, depth, _, Z, O = data
    keep = depth <= radius
    ix = np.cumsum(keep, dtype=np.int32)-1
    e = keep[R] & keep[C]
    R, C, W = ix[R[e]], ix[C[e]], W[e]
    assert keep[Z].all() and keep[O].all()
    Z, O = ix[Z], ix[O]
    N = int(keep.sum())
    lab = np.arange(N, dtype=np.int32)
    if seed:
        lab[Z] = Z[0]; lab[O] = O[0]
        lab = np.unique(lab, return_inverse=True)[1].astype(np.int32)
    trace = []
    while True:
        n = int(lab.max())+1
        trace.append(n)
        if np.intersect1d(lab[Z], lab[O]).size:
            return True, N, trace
        A = coo_matrix((W, (R, lab[C])), shape=(N,n)).tocsr().tocoo()
        r, b, w = A.row, A.col, A.data
        a = lab[r]
        if extra:
            z, o = lab[Z[0]], lab[O[0]]
            wz = np.zeros(N, np.int32); wo = wz.copy()
            wz[r[b == z]] = w[b == z]; wo[r[b == o]] = w[b == o]
            cost = np.where(lab == z, wo, np.where(lab == o, wz, np.minimum(wz,wo)))
            w = w + np.where((b == z) | (b == o), 0, cost[r])
        force = (a != b) & (w > 7)
        if not force.any():
            return False, N, trace
        eq = coo_matrix((np.ones(int(force.sum()), np.int32),
                         (a[force], b[force])), shape=(n,n))
        _, rel = connected_components(eq, directed=False)
        lab = rel[lab]

for split in [(5,), (2,3)]:
    data = build(split)
    print(split, "explicit table s0,s1:", check_upper(data), flush=True)

# The (2,3) obstruction suffices for both symmetry classes.
# Find the simplest successful inference rule, then the least radius
# for which that rule suffices. Outside neighbors are simply omitted.
for seed, extra in [(False, False), (True, False), (True, True)]:
    hit, _, tr = contract(data, 39, seed, extra)
    print("seed pins:", seed, "use extra cost:", extra,
          "contradiction:", hit, "full trace:", tr, flush=True)
    if hit:
        break
assert hit
lo, hi = 2, 39
while hi-lo > 1:
    mid = (lo+hi)//2
    if contract(data, mid, seed, extra)[0]:
        hi = mid
    else:
        lo = mid
hit, N, trace = contract(data, hi, seed, extra)
print("least successful radius:", hi, "vertices:", N, "class counts:", trace)
```
