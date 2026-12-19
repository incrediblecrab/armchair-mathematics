```python
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict
from heapq import heappush, heappop
from hashlib import sha256
from time import monotonic

start = monotonic()

def tableau_generators(n):
    # Coordinates: lambda gaps, then t[r,j] = number of j's in row r (zero based).
    ix = {}
    d = n
    for r in range(n):
        for j in range(r + 1):
            ix[r, j] = d
            d += 1
    ballot = []
    cuts = []
    for r in range(1, n):
        for j in range(1, r + 1):
            ballot.append(([ix[h, j-1] for h in range(j-1, r)],
                           [ix[h, j] for h in range(j, r+1)]))
        for j in range(r + 1):
            cuts.append(([r-1] + [ix[r-1, h] for h in range(j)],
                         [ix[r, h] for h in range(j+1)]))

    # Before column strictness, cumulative contents form an integral order cone.
    # Its nonzero 0/1 level sets are columns indexed by nonempty row subsets.
    seeds = [[i] for i in range(n)]
    for k in range(1, n+1):
        for rows in combinations(range(n), k):
            seeds.append([ix[r, j] for j, r in enumerate(rows)])

    W = 20
    guard = 1 << (W-1)
    mask = (1 << W)-1
    H = []
    for inds in seeds:
        x = tuple(int(i in inds) for i in range(d))
        v = x + tuple(sum(x[i] for i in p)-sum(x[i] for i in m)
                      for p, m in ballot)
        assert min(v) >= 0
        H.append((sum(a << (W*i) for i, a in enumerate(v)), len(inds)))
    lanes = d + len(ballot)

    # Exact dual Hilbert-basis algorithm. After each cut, maintain bases
    # on both sides until all opposite-sign sums reduce. Reduction is
    # coordinatewise dominance of *all* old slacks plus the signed new slack.
    for p, m in cuts:
        shift = W*lanes
        G = sum(guard << (W*i) for i in range(lanes+1))
        side = {1: [], -1: []}
        red = {1: [], 0: [], -1: []}
        keep = []
        seen = set()
        queue = []

        def accept(s, e, deg):
            sign = (e > 0) - (e < 0)
            full = s + (abs(e) << shift)
            red[sign].append(full)
            if sign:
                side[sign].append((s, e, deg))
            if sign >= 0:
                keep.append((full, deg))

        def pair(u, v):
            s = u[0]+v[0]
            deg = u[2]+v[2]
            assert deg < guard  # all individual slacks have absolute value <= degree
            if s not in seen:
                seen.add(s)
                heappush(queue, (deg, s, u[1]+v[1]))

        for s, deg in H:
            e = (sum((s >> (W*i)) & mask for i in p)
                 - sum((s >> (W*i)) & mask for i in m))
            accept(s, e, deg)
            seen.add(s)
        for u in side[1]:
            for v in side[-1]:
                pair(u, v)
        while queue:
            deg, s, e = heappop(queue)
            sign = (e > 0) - (e < 0)
            guarded = (s + (abs(e) << shift)) | G
            if any(((guarded-a) & G) == G for a in red[0]):
                continue
            if sign and any(((guarded-a) & G) == G for a in red[sign]):
                continue
            accept(s, e, deg)
            if sign:
                for v in side[-sign]:
                    pair((s, e, deg), v)
        H = keep
        lanes += 1

    boundaries = []
    for s, deg in H:
        x = tuple((s >> (W*i)) & mask for i in range(d))
        assert sum(x) == deg
        L = tuple(sum(x[r:n]) for r in range(n))
        U = tuple(sum(x[ix[r, j]] for r in range(j, n)) for j in range(n))
        V = tuple(L[r]+sum(x[ix[r, j]] for j in range(r+1)) for r in range(n))
        boundaries.append((L, U, V))
    return boundaries

@cache
def lr(D):
    L, U, V = D
    n = len(V)
    if any(p[-1] < 0 or any(a < b for a,b in zip(p,p[1:])) for p in D):
        return 0
    if sum(L)+sum(U) != sum(V) or any(l > v for l,v in zip(L,V)):
        return 0

    @cache
    def rows(r, old, prev):
        if r == n:
            return int(old == U)
        size = V[r]-L[r]
        caps = [min(U[j]-old[j], old[j-1]-old[j] if j else size)
                for j in range(r+1)]
        tail = [0]*(r+2)
        for j in range(r,-1,-1):
            tail[j] = tail[j+1]+caps[j]
        if tail[0] < size:
            return 0
        ceilings = ([L[r-1]-L[r]+sum(prev[:j]) for j in range(r+1)]
                    if r else [size])
        def assign(j, left, cur):
            if j == r+1:
                if left:
                    return 0
                t = cur+(0,)*(n-r-1)
                return rows(r+1, tuple(a+b for a,b in zip(old,t)), t)
            lo = max(0, left-tail[j+1])
            hi = min(left, caps[j], ceilings[j]-(size-left))
            return sum(assign(j+1,left-z,cur+(z,)) for z in range(lo,hi+1))
        return assign(0,size,())
    result = rows(0,(0,)*n,(0,)*n)
    rows.cache_clear()
    return result

def lin(A,B,m,n):
    return tuple(tuple(m*x+n*y for x,y in zip(p,q)) for p,q in zip(A,B))

def atoms(n):
    H = tableau_generators(n)
    projections = sorted(set(H))
    out = []
    for D in projections:
        if not any(B[2][0] < D[2][0] and lr(lin(D,B,1,-1))
                   for B in projections):
            out.append(D)
    print("rank, tableau generators, distinct projections, boundary atoms:",
          n, len(H), len(projections), len(out), flush=True)
    return out

def flags(D):
    L,U,V = D
    k = V[0]
    return k, (L,U,tuple(k-v for v in reversed(V)))

def euler(X,Y):
    k, arms = X
    h, targets = Y
    return k*h + sum(x*(y-z) for P,Q in zip(arms,targets)
                     for x,y,z in zip(P,Q,(h,)+Q[:-1]))

# Replay the smaller generator enumeration as a calibration.
A5 = atoms(5)
assert len(A5) == 44
A = atoms(6)
sig = Counter()
rigid = []
for D in A:
    X = flags(D)
    k, arms = X
    assert sum(map(sum,arms)) == 6*k
    c, q = lr(D), euler(X,X)
    sig[c,q] += 1
    # Common King weight: -6 at center and +1 at all 18 arm vertices.
    # LR positivity gives semistability. A proper semistable factorization
    # would split this boundary: its arm maps are injective by semistability,
    # and the last complementary flag dimension is zero in both factors.
    # Thus an indecomposable positive boundary is stable; q=1 checks rigidity.
    if c == 1 and q == 1:
        rigid.append((D,X))
print("atom histogram (LR coefficient, self Euler):", sorted(sig.items()))
print("rigid atom list SHA256:", sha256(repr([D for D,X in rigid]).encode()).hexdigest())

groups = defaultdict(list)
all_ext = Counter()
for (A,X),(B,Y) in combinations(rigid,2):
    if A[2][-1] == B[2][-1] == 0:
        continue
    a,b = sorted((-euler(X,Y),-euler(Y,X)))
    assert a >= 0
    all_ext[a,b] += 1
    if a:
        t = 1 if a+b >= 4 else 2 if a+b == 3 else 3
        groups[t,a,b].append((A,B))
print("six-part unordered pairs by sorted Ext counts:", sorted(all_ext.items()), flush=True)

def transpose(p):
    return tuple(sum(x >= j for x in p) for j in range(1,p[0]+1))

for (t,a,b), pairs in sorted(groups.items()):
    hist = Counter()
    seenD = set()
    best = None
    for A,B in pairs:
        D = lin(A,B,t,t)
        c = lr(D)
        hist[c] += 1
        seenD.add(D)
        if best is None or c < best[0]:
            best = (c,A,B,D)
        if c <= 3:
            print("FRONTIER HIT: c, Ext, multiplicity, A, B, D, conjugate:",
                  c,(a,b),t,A,B,D,tuple(map(transpose,D)),flush=True)
    print("Ext",(a,b),"multiplicities",(t,t),"pairs",len(pairs),
          "distinct boundaries",len(seenD),"exact LR histogram",sorted(hist.items()),
          "minimum witness (c,A,B,D)",best,flush=True)
print("elapsed seconds",round(monotonic()-start,2))
```
