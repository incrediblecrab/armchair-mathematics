```python
from itertools import permutations, combinations
from functools import lru_cache
import numpy as np

@lru_cache(None)
def setup(n):
    P = list(permutations(range(1, n+1)))
    pairs = list(combinations(range(n), 2))
    full = (1 << n) - 1
    masks = np.arange(1, full, dtype=np.int32)
    M = (masks[:, None] >> np.arange(n, dtype=np.int32)) & 1
    sizes = M.sum(axis=1)
    p = np.repeat(np.arange(1, n+1), n)[:, None]
    r = np.tile(np.arange(1, n+1), n)[:, None]
    prefix = (np.arange(1, n+1) <= p).astype(np.int32)
    offsets = {pi: (prefix - (np.array(pi) < r)) @ M.T for pi in P}
    moves = {}
    for i, j in pairs:
        di, dj = 1 << i, 1 << j
        A = masks[((masks & di) != 0) & ((masks & dj) == 0)]
        B = A ^ di ^ dj
        moves[i,j] = (A-1, B-1, [u for u in range(n) if u not in (i,j)])
    return P, pairs, full, M, sizes, prefix, r, offsets, moves

def swap(pi, i, j):
    a = list(pi)
    a[i], a[j] = a[j], a[i]
    return tuple(a)

def length(z):
    n = len(z)
    return sum(abs((z[j]-z[i])//n) for i,j in combinations(range(n), 2))

def search(w, J):
    n, L = len(w), length(w)
    P, pairs, full, M, sizes, prefix, r, offsets, moves = setup(n)
    Htop = (np.asarray(w) - r)//n + prefix
    largest = np.cumsum(np.sort(Htop, axis=1)[:, ::-1], axis=1)[:, sizes-1]
    # v_i = pi_i + n*h_i. Membership is M*h <= cap[pi].
    cap = {pi: (largest-offsets[pi]).min(axis=0).astype(np.int32) for pi in P}
    one = 1 << np.arange(n)
    groups = {}
    for pi in P:
        c = cap[pi]
        lo, hi = -c[(full ^ one)-1], c[one-1]
        width = hi-lo+1
        if np.any(width <= 0):
            continue
        first = np.indices(tuple(width[:-1]), dtype=np.int32).reshape(n-1,-1).T + lo[:-1]
        h = np.column_stack((first, -first.sum(axis=1, dtype=np.int32)))
        sums = h @ M.T
        ok = (sums <= c).all(axis=1)
        if not ok.any():
            continue
        h, sums = h[ok], sums[ok]
        ell = np.zeros(len(h), dtype=np.int32)
        d = np.zeros_like(ell)
        for i,j in pairs:
            A,B,_ = moves[i,j]
            cs = cap[swap(pi,i,j)]
            # Subsets A contain i only, B the corresponding j only.
            upper = (cs[A] - sums[:,B]).min(axis=1)
            neg_lower = (cs[B] - sums[:,A]).min(axis=1)
            d += np.maximum(0, upper+neg_lower+1)
            ell += abs(h[:,j]-h[:,i]-int(pi[j]<pi[i]))
        z = n*h + np.array(pi)
        maximal = np.logical_and.reduce([z[:,i]>z[:,i+1] for i in J])
        q = d-L
        assert np.all(q >= 0) and np.all(ell <= L)
        groups[pi] = h, ell, q, maximal

    digit_lo = min(int(g[0].min()) for g in groups.values())
    base = 1 + max(int(g[0].max()) for g in groups.values()) - digit_lo
    def keys(h, rest):
        key = h[:,rest[0]]-digit_lo
        for u in rest[1:]:
            key = base*key + h[:,u]-digit_lo
        return key

    def neighbors(z):
        pi = tuple((v-1)%n+1 for v in z)
        h = (np.array(z)-pi)//n
        for i,j in pairs:
            target = swap(pi,i,j)
            if target not in groups:
                continue
            H,E,Q,X = groups[target]
            rest = moves[i,j][2]
            for a in np.flatnonzero((H[:,rest] == h[rest]).all(axis=1)):
                y = tuple(map(int, n*H[a]+target))
                yield (i+1,j+1), int(H[a,i]-h[j]), y, int(E[a]), int(Q[a]), bool(X[a])

    def intervals(z):
        by = {pair:[] for pair in combinations(range(1,n+1),2)}
        for pair,k,*_ in neighbors(z):
            by[pair].append(k)
        out = []
        for ks in by.values():
            if ks:
                assert len(ks) == max(ks)-min(ks)+1
                out.append((min(ks),max(ks)))
            else:
                out.append(None)
        return out

    # A target is a reflection neighbor exactly when its residue permutation
    # is swapped and all coordinates outside i,j agree. Within such a bucket,
    # its length determines whether the edge is upward.
    stats = np.zeros(6, dtype=np.int64)
    example = None
    for pi,(h,ell,q,mx) in groups.items():
        ids = np.flatnonzero(mx & (q==0))
        stats[:3] += (len(h), np.count_nonzero(mx), len(ids))
        if not len(ids):
            continue
        E = ell[ids]
        up_max, up_other = np.zeros(len(ids),bool), np.zeros(len(ids),bool)
        for i,j in pairs:
            target = swap(pi,i,j)
            if target not in groups:
                continue
            H,Y,Q,X = groups[target]
            pos = Q>0
            if not pos.any():
                continue
            rest = moves[i,j][2]
            src, dst = keys(h[ids],rest), keys(H,rest)
            for flag, acc in ((X,up_max),(~X,up_other)):
                use = pos & flag
                if use.any():
                    highest = np.full(base**len(rest), -1, dtype=np.int32)
                    np.maximum.at(highest, dst[use], Y[use])
                    acc |= highest[src] > E
        miss = up_other & ~up_max
        stats[3:] += (np.count_nonzero(up_other | up_max),
                      np.count_nonzero(up_other), np.count_nonzero(miss))
        if miss.any():
            a = ids[np.flatnonzero(miss)[0]]
            x = tuple(map(int,n*h[a]+pi))
            ups = [t for t in neighbors(x) if t[3]>ell[a]]
            witness = next(t for t in ups if t[4]>0)
            print("COUNTEREXAMPLE w,L,x,length(x),I(x):",w,L,x,length(x),intervals(x))
            print("positive (pair,k,y,length,q,maximal), I(y):",witness,intervals(witness[2]))
            for t in ups:
                if t[5]:
                    print("maximal upward:",t,intervals(t[2]))
            return stats, example, True
        if example is None and up_other.any():
            a = ids[np.flatnonzero(up_other)[0]]
            x = tuple(map(int,n*h[a]+pi))
            pos = [t for t in neighbors(x) if t[3]>ell[a] and t[4]>0]
            example = (w,x,next(t for t in pos if not t[5]),next(t for t in pos if t[5]))
    return stats, example, False

families = [
    ("3A", [( (a,b), (2+3*(a+b),1-3*a,3-3*b))
            for a in range(1,17) for b in range(a+1)], (0,)),
    ("3B", [(m,(1+6*m,2-9*m,3+3*m)) for m in range(1,17)], (0,)),
    ("4", [((a,b),(3+4*a,1-4*b,4+4*b,2-4*a))
           for a in range(2,9) for b in range(1,a)], (0,2)),
]
print("columns: |Iw|, maximal, zero maximal, with positive up, with nonmaximal positive up, missed")
for name, cases, J in families:
    total = np.zeros(6,dtype=np.int64)
    first = None
    for param,w in cases:
        counts, example, hit = search(w,J)
        if hit:
            print("family and parameter:",name,param,flush=True)
            raise SystemExit
        total += counts
        if first is None and example is not None:
            first = (param,example)
    print(name,"tops",len(cases),"totals",total.tolist(),"first mixed example",first,flush=True)
```
