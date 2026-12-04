```python
from itertools import combinations, permutations
from math import gcd
import numpy as np

V = range(7)
lines = [tuple(sorted((j-a) % 7 for a in (0, 1, 3))) for j in V]
triples = list(combinations(V, 3))
layouts = {}
for p in permutations(V):
    key = tuple(sorted(triples.index(tuple(sorted(p[i] for i in L))) for L in lines))
    layouts.setdefault(key, p)
assert len(layouts) == 30
inc = np.zeros((35, 30), dtype=np.int32)
for col, key in enumerate(layouts):
    inc[list(key), col] = 1
perms = list(layouts.values())

def mask(A):
    return sum(1 << x for x in A)

def rot(x, s, n):
    return ((x << s) | (x >> (n-s))) & ((1 << n)-1)

def certificate(n, D, t):
    full = (1 << n)-1
    B = full ^ D
    X = [rot(D, s, n) for s in t]
    H = [X[a] & X[b] & X[c] for a,b,c in lines]
    for h in H:
        for k in H:
            assert any((full ^ (h | k)) & rot(B,s,n) == rot(B,s,n) for s in t)
    omissions = set()
    for h in H:
        u = h
        while True:
            omissions.add(u)
            if u == 0:
                break
            u = (u-1) & h
    pts = lambda x: tuple(i for i in range(n) if (x >> i) & 1)
    return dict(n=n, D=pts(D), t=t, holes=list(map(pts,H)),
                N=len(omissions), threshold=1 << D.bit_count())

for n in range(7, 18):
    full = (1 << n)-1
    # Intersection weights are invariant under a common translation of their shifts.
    ids, reps = {}, {}
    for k in (3, 5, 6, 7):
        idx, rr = {}, []
        for tail in combinations(range(1,n), k-1):
            A = (0,) + tail
            x = mask(A)
            if x not in idx:
                j = len(rr)
                rr.append(A)
                for s in range(n):
                    idx[rot(x,s,n)] = j
        ids[k], reps[k] = idx, np.array(rr, dtype=np.intp)
    T = reps[7]
    gather = {}
    for k in (3,5,6):
        sub = list(combinations(V,k))
        gather[k] = np.array([[ids[k][mask(int(row[i]) for i in A)] for A in sub]
                              for row in T], dtype=np.intp)
    wp = np.array([1 << x.bit_count() for x in range(full+1)], dtype=np.int32)
    seen = bytearray(full+1)
    units = [u for u in range(1,n) if gcd(u,n) == 1]
    nd = evaluated = ties = 0
    best, tie = None, None
    for D in range(1,full):
        d = D.bit_count()
        if seen[D] or d < 2 or n-d < 4:
            continue
        pts = [i for i in range(n) if D & (1 << i)]
        for u in units:
            v = mask((u*i) % n for i in pts)
            for s in range(n):
                seen[rot(v,s,n)] = 1
        nd += 1
        cap = 1 << d
        X = np.array([rot(D,s,n) for s in range(n)], dtype=np.int32)
        def weights(k):
            return wp[np.bitwise_and.reduce(X[reps[k]], axis=1)]
        W3 = weights(3)[gather[3]]
        keep = np.flatnonzero(8 * W3.max(axis=1) > cap)
        if not len(keep):
            continue
        base = (3 * weights(6)[gather[6][keep]].sum(axis=1)
                - weights(5)[gather[5][keep]].sum(axis=1) - 6 * weights(7)[keep])
        N = W3[keep] @ inc + base[:,None]
        evaluated += N.size
        def shifts(r,c):
            return tuple(int(T[keep[r],i]) for i in perms[c])
        if N.max() > cap:
            r,c = np.unravel_index(N.argmax(), N.shape)
            cert = certificate(n,D,shifts(r,c))
            assert cert["N"] == N[r,c]
            print("COUNTEREXAMPLE", cert, flush=True)
            raise SystemExit
        ties += int(np.count_nonzero(N == cap))
        if tie is None and N.max() == cap:
            r,c = np.unravel_index(N.argmax(), N.shape)
            tie = (D, shifts(r,c))
        below = np.where(N < cap, N, -1)
        z = int(below.max())
        if z >= 0 and (best is None or z * best[1] > cap * best[0]):
            r,c = np.unravel_index(below.argmax(), below.shape)
            best = (z, cap, D, shifts(r,c))
    print("n", n, "D_affine_reps", nd, "layouts_before_prune", nd*len(T)*30,
          "evaluated", evaluated, "ties", ties,
          "best_screened_strict_ratio", best[:2] if best else None, flush=True)
    if n in (7,14,17) and tie:
        print("tie_certificate", certificate(n,*tie), flush=True)
    if n == 17 and best:
        cert = certificate(n,best[2],best[3])
        assert cert["N"] == best[0]
        print("strict_certificate", cert, flush=True)
```
