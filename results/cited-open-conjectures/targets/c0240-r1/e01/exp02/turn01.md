```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import gcd
import numpy as np

V = tuple(range(7))
L = [tuple(sorted((i, (i+1) % 7, (i+3) % 7))) for i in V]
Q = list(combinations(V, 3))
planes, seen = [], set()
for p in permutations(V):
    h = tuple(Q.index(tuple(sorted(p[j] for j in line))) for line in L)
    if tuple(sorted(h)) not in seen:
        seen.add(tuple(sorted(h)))
        planes.append((p, h))
assert len(planes) == 30
P = np.array([h for p, h in planes])
pc = np.array([x.bit_count() for x in range(65536)], dtype=np.int32)

def rot(x, t, n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def certificate(n, D, t):
    from functools import reduce
    from operator import and_
    a = [rot(D, j, n) for j in t]
    def f(I):
        return 1 << reduce(and_, (a[j] for j in I)).bit_count()
    groups = [[f(I) for I in L],
              [f([j for j in V if j not in uv]) for uv in combinations(V, 2)],
              [f([j for j in V if j != u]) for u in V], [f(V)]]
    N = sum(c*sum(g) for c,g in zip((1,-1,3,-6), groups))
    runs = [(i, next(k for k in range(1,n+1)
                     if not (D >> ((i+k) % n)) & 1))
            for i in range(n) if (D >> i) & 1 and not (D >> ((i-1) % n)) & 1]
    return dict(n=n, D_runs_start_length=runs, offsets=t, terms=groups,
                N=N, target=1 << D.bit_count())

for m in (1, 2, 5):
    n = 7*m
    D = sum(1 << (j % n) for j in (0,-m,-3*m))
    c = certificate(n, D, [j*m for j in V])
    assert c["N"] == c["target"] == 8
    print("seed", m, c if m == 1 else c["N"], flush=True)

def stats():
    return dict(tested=0, survived=0, ties=0, distinct_ties=0,
                best_distinct=None, best_strict_distinct=None)

def powers(a, subsets):
    q = np.asarray(subsets)
    x = a[:,q[:,0]].copy()
    for j in range(1, q.shape[1]):
        x &= a[:,q[:,j]]
    return 1 << (pc[x & 65535] + pc[x >> 16])

def sweep(n, Ds, Ts, all_planes, st):
    Ds = np.asarray(Ds, dtype=np.int64).reshape(-1,1)
    Ts = np.asarray(Ts, dtype=np.int64).reshape(-1,7)
    a = rot(Ds, Ts, n)
    r = len(a)
    Drow = np.broadcast_to(Ds[:,0], (r,))
    Trow = np.broadcast_to(Ts, (r,7))
    d = pc[Drow & 65535] + pc[Drow >> 16]
    target = 1 << d
    if all_planes:
        branches = powers(a, Q)[:,P]
    else:
        branches = powers(a, L)[:,None,:]
    live = 8*branches.max(axis=2) > target[:,None]
    st["tested"] += live.size
    rows, h = np.nonzero(live)
    st["survived"] += len(rows)
    if not len(rows):
        return
    active, inv = np.unique(rows, return_inverse=True)
    b = a[active]
    corr = (-powers(b, list(combinations(V,5))).sum(axis=1)
            + 3*powers(b, list(combinations(V,6))).sum(axis=1)
            - 6*powers(b,[V])[:,0])
    N = branches[rows,h].sum(axis=1) + corr[inv]
    targets = target[rows]
    def witness(k):
        i = rows[k]
        perm = planes[h[k]][0] if all_planes else V
        return n, int(Drow[i]), [int(Trow[i,j]) for j in perm]
    win = np.flatnonzero(N > targets)
    if len(win):
        c = certificate(*witness(win[0]))
        assert c["N"] == N[win[0]] > c["target"]
        print("COUNTEREXAMPLE", c, flush=True)
        raise SystemExit
    distinct = np.all(np.diff(np.sort(b,axis=1),axis=1) != 0,axis=1)[inv]
    st["ties"] += int(np.count_nonzero(N == targets))
    st["distinct_ties"] += int(np.count_nonzero(distinct & (N == targets)))
    scaled = N << (n-d[rows])
    for key, keep in [("best_distinct",distinct),
                      ("best_strict_distinct",distinct & (N < targets))]:
        ix = np.flatnonzero(keep)
        if len(ix):
            k = ix[np.argmax(scaled[ix])]
            ratio = Fraction(int(N[k]), int(targets[k]))
            if st[key] is None or ratio > st[key][0]:
                st[key] = (ratio, witness(k), int(N[k]), int(targets[k]))

def offset_sets(n):
    seen, ans = set(), []
    for tail in combinations(range(1,n),6):
        T = (0,)+tail
        mask = sum(1 << j for j in T)
        if mask not in seen:
            ans.append(T)
            seen.update(rot(mask,j,n) for j in range(n))
    return np.array(ans)

def complements(n):
    full, seen = (1 << n)-1, set()
    for D in range(1,full):
        if D in seen or not 3 <= D.bit_count() <= n-4:
            continue
        if (D & ~rot(D,1,n)).bit_count() > 3:
            continue
        for u in range(1,n):
            if gcd(u,n) == 1:
                x = sum(1 << ((j*u)%n) for j in range(n) if (D >> j)&1)
                seen.update(rot(x,t,n) for t in range(n))
        yield D

s = stats()
for n in range(7,19):
    T = offset_sets(n)
    for D in complements(n):
        sweep(n,[D],T,True,s)
    print("three-interval, through n =", n, s, flush=True)

s = stats()
for widths in product((1,2,3), repeat=7):
    if any(widths[j:]+widths[:j] < widths for j in range(1,7)):
        continue
    n, starts, ds = 0, [], np.array([0], dtype=np.int64)
    for w in widths:
        starts.append(n)
        suffixes = np.array([((1 << w)-(1 << k)) << n for k in range(w+1)])
        ds = (ds[:,None] | suffixes).ravel()
        n += w
    d = pc[ds & 65535] + pc[ds >> 16]
    ds = ds[(d >= 3) & (n-d >= 4)]
    if len(ds):
        sweep(n,ds,[starts],False,s)
print("block widths 1..3, every prefix length, cyclic width representatives:",s)
```
