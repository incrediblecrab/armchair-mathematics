```python
from itertools import combinations, permutations
from functools import reduce
from operator import and_
import numpy as np

V = range(7)
L = [tuple(sorted((j-a) % 7 for a in (0, 1, 3))) for j in V]
C = {k: list(combinations(V, k)) for k in (3, 5, 6)}
layouts = {}
for p in permutations(V):
    key = tuple(sorted(C[3].index(tuple(sorted(p[i] for i in line))) for line in L))
    layouts.setdefault(key, p)
P = list(layouts.values())
I = np.array(list(layouts), dtype=np.intp)
assert I.shape == (30, 7)

def necklaces(q):
    a = [0]*8
    def visit(t, p):
        if t == 8:
            if 7 % p == 0:
                yield tuple(a[1:])
            return
        a[t] = a[t-p]
        yield from visit(t+1, p)
        for j in range(a[t-p]+1, q):
            a[t] = j
            yield from visit(t+1, t)
    yield from visit(1, 1)

lut = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
def pop(x):
    return lut[x & 65535] + lut[(x >> 16) & 65535] + lut[x >> 32]

def cert(n, D, t):
    full = (1 << n)-1
    def rot(x,s):
        return ((x << s) | (x >> (n-s))) & full
    H = [reduce(and_, (rot(D,t[i]) for i in line)) for line in L]
    B = full ^ D
    for j in V:
        for k in range(j+1):
            assert any(rot(B,s) & (H[j] | H[k]) == 0 for s in t)
    inter = [full]*128
    for a in range(1,128):
        b = a & -a
        inter[a] = inter[a ^ b] & H[b.bit_length()-1]
    N = sum((1 if a.bit_count()%2 else -1) << inter[a].bit_count()
            for a in range(1,128))
    pts = lambda h: tuple(i for i in range(n) if (h >> i) & 1)
    return dict(n=n, D=pts(D), t=t, H=list(map(pts,H)), N=N, cap=1 << D.bit_count())

def run(m):
    n = 7*m
    full = (1 << n)-1
    Ds = []
    for h in necklaces(m+1):
        if 2 <= sum(h) <= n-4:
            Ds.append(sum(((1 << a)-1) << (m*i) for i,a in enumerate(h)))
    # Common translation normalizes the offsets to minimum zero; rotating the
    # seven blocks permutes the 30 layouts and translates every shift equally.
    Ts = [tuple(m*i + v[i] for i in V) for v in necklaces(3) if min(v) == 0]
    tri_ids, canon = [], {}
    for t in Ts:
        ids = []
        for A in C[3]:
            xyz = [t[i] for i in A]
            k = min(tuple(sorted((x-y) % n for x in xyz)) for y in xyz)
            ids.append(canon.setdefault(k, len(canon)))
        tri_ids.append(np.array(ids, dtype=np.intp))
    screened = ties = genuine = 0
    best = -1
    example = witness = None
    for start in range(0,len(Ds),2048):
        D = np.array(Ds[start:start+2048], dtype=np.int64)
        d = pop(D).astype(np.int64)
        cap = 1 << d
        X = np.array([((D << s) | (D >> (n-s))) & full for s in range(n)])
        lengths = np.array([pop(X[a] & X[b] & X[c]) for a,b,c in canon])
        for t,ids in zip(Ts,tri_ids):
            ell = lengths[ids]
            use = np.flatnonzero(ell.max(axis=0) + 2 >= d)
            if not len(use):
                continue
            screened += 30*len(use)
            Y = X[np.ix_(t,use)]
            ell = ell[:,use]
            W = np.left_shift(np.int64(1), ell.astype(np.int64))
            def weight(A):
                return np.left_shift(np.int64(1), pop(reduce(and_, (Y[i] for i in A))).astype(np.int64))
            base = 3*sum(weight(A) for A in C[6]) - sum(weight(A) for A in C[5]) - 6*weight(V)
            N = sum(W[I[:,k]] for k in V) + base
            cap1 = cap[use]
            if np.any(N > cap1):
                r,c = map(int,np.argwhere(N > cap1)[0])
                obj = cert(n,int(D[use[c]]),tuple(t[i] for i in P[r]))
                assert obj["N"] == N[r,c] > obj["cap"]
                print("COUNTEREXAMPLE",obj,flush=True)
                return True
            r,c = np.nonzero(N == cap1)
            ties += len(r)
            if len(r):
                nontrivial = ell[I[r],c[:,None]].max(axis=1) < d[use[c]]
                genuine += int(nontrivial.sum())
                if witness is None and np.any(nontrivial):
                    k = int(np.flatnonzero(nontrivial)[0])
                    witness = cert(n,int(D[use[c[k]]]),tuple(t[i] for i in P[r[k]]))
                    assert witness["N"] == witness["cap"]
            scaled = np.where(N < cap1, N << (n-d[use]), -1)
            z = int(scaled.max())
            if z > best:
                best = z
                r,c = np.unravel_index(scaled.argmax(),scaled.shape)
                example = (int(N[r,c]),int(cap1[c]),int(D[use[c]]),tuple(t[i] for i in P[r]))
    print("m",m,"prefix_necklaces",len(Ds),"shift_necklaces",len(Ts),
          "layouts_before_prune",30*len(Ds)*len(Ts),"evaluated",screened,
          "ties",ties,"ties_without_full_generator",genuine,
          "best_screened_strict_N_cap",example[:2] if example else None,flush=True)
    if example:
        obj = cert(n,example[2],example[3])
        assert (obj["N"],obj["cap"]) == example[:2]
        print("strict_witness",obj,flush=True)
    if witness:
        print("nonprincipal_tie",witness,flush=True)
    return False

for m in (3,4,5,6):
    if run(m):
        break
```
