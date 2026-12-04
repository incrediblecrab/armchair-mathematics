```python
import itertools as it
import math
import tempfile
from pathlib import Path
import numpy as np

out = Path(tempfile.mkdtemp(prefix="lr_middle_cut_"))
print("DATA", out, flush=True)

def cell_lr(lam, mu, nu, cap=None):
    """Independent LR reading-word count, used on small shapes."""
    n = len(lam)
    if sum(lam) + sum(mu) != sum(nu) or any(x > y for x, y in zip(lam, nu)):
        return 0
    cells = [(r, c) for r in range(n) for c in range(nu[r]-1, lam[r]-1, -1)]
    used, filled = [0]*n, {}
    def visit(t):
        if t == len(cells):
            return 1
        r, c = cells[t]
        lo = filled.get((r-1, c), -1) + 1
        hi = min(r, filled.get((r, c+1), n-1))
        count = 0
        for a in range(lo, hi+1):
            if used[a] == mu[a] or (a and used[a] >= used[a-1]):
                continue
            used[a] += 1
            filled[r, c] = a
            count += visit(t+1)
            used[a] -= 1
            del filled[r, c]
            if cap is not None and count >= cap:
                return cap
        return count
    return visit(0)

def mixed_horns(n, k):
    subs = [s for s in it.combinations(range(n), k) if s[0] < k <= s[-1]]
    shapes = {s: tuple(reversed([v-j for j, v in enumerate(s)])) for s in subs}
    triples = [(i,j,h) for i in subs for j in subs for h in subs
               if cell_lr(shapes[i], shapes[j], shapes[h], 2) == 1]
    return np.array(triples, dtype=int).transpose(1, 0, 2)

def model(blocks):
    n = sum(blocks)
    block = [h for h, sz in enumerate(blocks) for _ in range(sz)]
    edges = list(it.combinations(range(n), 2))
    external = [(i,j) for i,j in edges if block[i] != block[j]]
    longs = [(i,j) for i,j in edges if block[i] == block[j] and j == i+2]
    eye = np.eye(len(edges), dtype=int)
    e = dict(zip(edges, eye))
    S = np.zeros((len(edges), n-1), dtype=int)
    C = np.zeros((len(edges), len(external)), dtype=int)
    U = np.zeros((len(edges), len(longs)), dtype=int)
    for mat, pairs in [(C, external), (U, longs)]:
        for h, edge in enumerate(pairs):
            mat[edges.index(edge), h] = 1
    for t in range(1,n):
        if block[t-1] == block[t]:
            h = edges.index((t-1,t))
            S[h,t-1] = 1
            C[h] = [-int(i < t <= j) for i,j in external]
            U[h] = [-int(i < t <= j) for i,j in longs]

    H, gap_indices = [], []
    def add(row, gap=-1):
        H.append(row)
        gap_indices.append(gap)
    for i,j in edges:
        if block[i] == block[j]:
            add(-e[i,j])
    for j in range(1,n):
        for a in range(j):
            add(sum(e[i,j] for i in range(a+1)) -
                sum(e[i,j-1] for i in range(a)), j-1)
    for i in range(n-1):
        for b in range(i+1,n):
            add(sum(e[i,j] for j in range(b,n)) -
                sum(e[i+1,j] for j in range(b+1,n)), n-1+i)
    H = np.array(H)
    gaps = np.zeros((len(H), 2*(n-1)), dtype=int)
    for row, col in enumerate(gap_indices):
        if col >= 0:
            gaps[row,col] = 1
    G, V, K = H@C, H@U, np.column_stack((-H@S, gaps))
    assert np.all(np.abs(V).sum(axis=1) <= 1)
    return G, V, K

def comp(t, n):
    for bars in it.combinations(range(t+n-1), n-1):
        ends = (-1,) + bars + (t+n-1,)
        yield tuple(b-a-1 for a,b in zip(ends, ends[1:]))

def patterns(blocks, total):
    if len(blocks) == 2:
        return np.array(list(comp(total, math.prod(blocks))), dtype=np.int32)
    assert blocks == (1,3,1)
    # z units cross both end cuts; each remaining marginal has total total-z.
    return np.array([a+(z,)+b for z in range(total+1)
                     for a in comp(total-z,3) for b in comp(total-z,3)], dtype=np.int32)

def counts(model_data, crossing, params, M):
    G, V, K = model_data
    D = (crossing @ G.T).astype(np.int32)
    rhs = (M * (params @ K.T)).astype(np.int32)
    assert np.max(np.abs(D), initial=0) < 1000 and np.max(np.abs(rhs), initial=0) < 1000
    zero = ~V.any(axis=1)
    groups = [zero] + [V[:,j] == sign for j in range(V.shape[1]) for sign in (-1,1)]
    Ds = [np.ascontiguousarray(D[:,g]) for g in groups]
    ans = []
    step = max(1, min(128, 1200000 // (len(crossing)*max(1, max(g.sum() for g in groups)))))
    for start in range(0, len(rhs), step):
        R = rhs[start:start+step]
        def slack(i):
            return np.ascontiguousarray(R[:,groups[i]])[:,None,:] - Ds[i][None,:,:]
        ways = np.all(slack(0) >= 0, axis=2).astype(np.int64)
        for j in range(V.shape[1]):
            lo_neg = slack(1+2*j).min(axis=2)
            hi = slack(2+2*j).min(axis=2)
            ways *= np.maximum(0, hi + lo_neg + 1)
        ans.extend(ways.sum(axis=1).tolist())
    return np.array(ans, dtype=np.int64)

def partitions(params, n):
    s,l,m = np.split(params, 3, axis=1)
    z = np.zeros((len(s),1), dtype=int)
    L = np.column_stack((np.cumsum(l[:,::-1],axis=1)[:,::-1], z))
    B = np.column_stack((np.cumsum(m[:,::-1],axis=1)[:,::-1], z))
    cuts = np.column_stack((z,s,z))
    N = L + B + cuts[:,:-1] - cuts[:,1:]
    return np.stack((L,B,N), axis=1)

for blocks, deficit in [((3,3),1), ((2,3),1), ((1,3,1),1), ((3,3),2), ((2,3),2)]:
    n = sum(blocks)
    name = "".join(map(str,blocks)) + "_d" + str(deficit)
    rng = np.random.default_rng(20261204 + int("".join(map(str,blocks)))*10 + deficit)
    cutcols = np.cumsum(blocks)[:-1]-1
    # Exhaust binary boundary gaps at fixed peripheral cuts of one.
    binary = np.array(list(it.product((0,1), repeat=2*(n-1))), dtype=int)
    s0 = np.ones((len(binary),n-1), dtype=int)
    s0[:,cutcols] = deficit
    # Also sample larger, strictly positive peripheral cuts, allowing chamber walls.
    s = rng.integers(1,6,size=(8192,n-1))
    s[:,cutcols] = deficit
    l,m = rng.choice([0,0,1,1,2,3,4,5], size=(2,len(s),n-1))
    pad = np.pad(s, ((0,0),(1,1)))
    need = np.maximum(0, 2*s-pad[:,:-2]-pad[:,2:]-l-m)
    side = rng.integers(2, size=s.shape)
    l += side*need
    m += (1-side)*need
    P = np.unique(np.vstack((np.column_stack((s0,binary)), np.column_stack((s,l,m)))),axis=0)
    T = partitions(P,n)
    valid = (T[:,2] >= T[:,0]).all(axis=1) & (np.diff(T[:,2],axis=1) <= 0).all(axis=1)
    P,T = P[valid],T[valid]
    data = model(blocks)
    f1 = counts(data, patterns(blocks,deficit), P, 1)
    P,T = P[f1 == 3],T[f1 == 3]
    f2 = counts(data, patterns(blocks,2*deficit), P, 2)
    I,J,H = mixed_horns(n,n//2)
    hs = T[:,0,I].sum(axis=2) + T[:,1,J].sum(axis=2) - T[:,2,H].sum(axis=2)
    assert np.all(hs >= 0)
    mixed = np.stack([(hs == v).any(axis=1) for v in (0,1,2)],axis=1)
    np.savez_compressed(out/(name+".npz"), params=P, triples=T, f2=f2, mixed=mixed,
                        G=data[0], V=data[1], K=data[2], blocks=blocks, deficit=deficit)
    vals, nums = np.unique(f2,return_counts=True)
    print(name, "valid", len(f1), "F1=3", len(P), "F2_hist", dict(zip(vals.tolist(),nums.tolist())),
          "mixed_Horn_slack_0_1_2", mixed.sum(axis=0).tolist(), flush=True)
    bad = np.flatnonzero(~np.isin(f2,[5,6]))
    for h in bad[:3]:
        print("CANDIDATE", T[h].tolist(), "cuts", P[h,:n-1].tolist(), "F2", int(f2[h]), flush=True)
    for v in (5,6):
        group = np.flatnonzero(f2 == v)
        if not len(group):
            continue
        h = min(group, key=lambda a: (T[a,1].sum(), T[a,2].sum()))
        triple = T[h].tolist()
        assert cell_lr(*triple) == 3
        assert cell_lr(*[[2*x for x in part] for part in triple]) == v
        f3 = counts(data, patterns(blocks,3*deficit), P[h:h+1],3)[0]
        print(" example", triple, "cuts", P[h,:n-1].tolist(), "F(1..3)", [3,v,int(f3)], flush=True)
```
