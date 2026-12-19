```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random
from time import monotonic
import numpy as np

# Adversarial search: minimize the exact D14(0) on eight-direction failures.
# At each such set, also evaluate EVERY one-point replacement exactly, even
# replacements outside the search class. A zero score always triggers a
# fresh descending-cardinality DP on the actual 29 points.
rng = Random(140514)
nrng = np.random.default_rng(140514)
start = monotonic()
xy = [divmod(z, 14) for z in range(196)]
par = [2*(x % 2)+y % 2 for x, y in xy]
rows = [[(y-d*x) % 7 if d < 7 else x % 7 for x, y in xy] for d in range(8)]
sing = [tuple(int(i == a)+int(i == b) for i in range(4))
        for a, b in combinations_with_replacement(range(4), 2)]

@lru_cache(None)
def plans(m):
    return tuple(p for p in product(*(range(min(12, n//2)+1) for n in m))
                 if sum(p) == 12 and any(
                     all(2*p[i]+s[i] <= m[i] for i in range(4))
                     and len({(p[i]+s[i]) % 2 for i in range(4)}) == 1
                     for s in sing))

@lru_cache(None)
def table(h):
    best = {0: 0}
    for v in h:
        nxt = {}
        for a, mx in best.items():
            for j in range(min(v//2, 6-a)+1):
                nxt[a+j] = min(nxt.get(a+j, 8), max(mx, v-2*j))
        best = nxt
    m = sum(h)
    out = [0]*(min(12, m//2)+1)
    for a, mx in best.items():
        r = m-2*a
        for b in range(min(6, r//2, r-mx)+1):
            out[a+b] |= 1 << a
    return tuple(out)

@lru_cache(None)
def plus(u, v):
    out = 0
    while u:
        l = u & -u
        out |= v << (l.bit_length()-1)
        u -= l
    return out & 127

@lru_cache(maxsize=90000)
def passes(hist):
    m = tuple(map(sum, hist))
    t = tuple(map(table, hist))
    return any(plus(plus(t[0][a], t[1][b]), plus(t[2][c], t[3][d])) & 64
               for a, b, c, d in plans(m))

def classify(A, require_new=False):
    # Return None unless all eight directions fail. "New" excludes all
    # three exhaustively covered carrier classes in the earlier runs.
    old = False
    longest = [0]*4
    for row in rows:
        h = [[0]*7 for _ in range(4)]
        for z in A:
            h[par[z]][row[z]] += 1
        hist = tuple(tuple(sorted(v)) for v in h)
        if passes(hist):
            return None
        old |= (sum(v[-1] for v in hist) >= 24
                or sum(7-v.count(0) for v in hist) <= 5)
        if require_new and old:
            return None
        for i in range(4):
            longest[i] = max(longest[i], hist[i][-1])
    old |= min(longest) == 7
    return None if require_new and old else ("covered_carrier" if old else "outside_carriers")

back = np.array([[14*((u-x) % 14)+(v-y) % 14 for u, v in xy]
                 for x, y in xy], dtype=np.intp)
neg = back[:, 0]
mul = np.array([[14*((k*x) % 14)+(k*y) % 14 for x, y in xy] for k in range(15)],
               dtype=np.intp)

def exact(A):
    assert len(A) == len(set(A)) == 29
    D = np.zeros((15, 196), dtype=np.int64)
    D[0, 0] = 1
    pref = [D.astype(bool)]
    for i, z in enumerate(A, 1):
        j = min(14, i)
        D[j:0:-1] += D[j-1::-1, back[z]]
        pref.append(D.astype(bool))
    assert int(D[14].sum()) == comb(29, 14)
    if not D[14, 0]:
        assert classify(A) is not None
        print("COUNTEREXAMPLE:", sorted(xy[z] for z in A), "D14(0)=0", flush=True)
        raise SystemExit
    j, s, W = 14, 0, []
    for i in range(28, -1, -1):
        if not pref[i][j, s]:
            W.append(A[i])
            s = back[A[i], s]
            j -= 1
            assert pref[i][j, s]
    assert j == s == 0 and len(set(W)) == 14
    assert all(sum(xy[z][k] for z in W) % 14 == 0 for k in (0, 1))
    return D, W

def swap_scores(A, D):
    # Divide the subset generating polynomial by (1 + t X^v) to
    # delete v. Only coefficients through t^14 are needed, so this
    # division is an exact finite alternating sum in the group ring.
    I = np.array(A)
    base = np.zeros(29, dtype=np.int64)
    ext = np.zeros((29, 196), dtype=np.int64)
    for l in range(15):
        v = mul[l, I]
        sign = 1-2*(l % 2)
        base += sign*D[14-l, neg[v]]
        if l <= 13:
            ext += sign*D[13-l, back[v[:, None], neg]]
    assert base.min() >= 0 and ext.min() >= 0
    scores = base[:, None]+ext
    assert np.all(scores[np.arange(29), I] == D[14, 0])
    return scores

def lift(p, r):
    return r+7*((p-r) % 2)

def pt(i, x, y):
    return 14*lift(i//2, x)+lift(i % 2, y)

def root(attempt):
    if attempt % 3 == 0:
        U = {14*x+y for x in range(14) for y in (0, 1)}
        # Randomize the two-row carrier by a common affine shear and shift.
        a, b, c = rng.randrange(14), rng.randrange(14), rng.randrange(14)
        U = {14*((x+b) % 14)+(y+a*x+c) % 14 for x, y in map(xy.__getitem__, U)}
    else:
        ds = (rng.sample(range(8), 4) if attempt % 3 == 1
              else [rng.randrange(8) for _ in range(4)])
        U = set()
        for i, d in enumerate(ds):
            c = rng.randrange(7)
            U.update(pt(i, x, (d*x+c) % 7) if d < 7 else pt(i, c, x)
                     for x in range(7))
    k = rng.randrange(1, 7) if attempt % 3 == 0 else rng.randrange(1, 4)
    add = rng.sample(sorted(set(range(196))-U), k+1)
    U.difference_update(rng.sample(sorted(U), k))
    return sorted(U.union(add))

def mask(A):
    return sum(1 << z for z in A)

cuts = []
stats = Counter()
root_types = Counter()
profiles = Counter()
minima = {}
best_neighbor = None

def record(key, value, A, W):
    if key not in minima or value < minima[key][0]:
        minima[key] = (value, sorted(xy[z] for z in A), sorted(xy[z] for z in W))

def walk(A, tag, far):
    global best_neighbor
    predicted = None
    for step in range(36):
        rng.shuffle(A)
        S = mask(A)
        D, W = exact(A)
        val = int(D[14, 0])
        assert predicted is None or val == predicted
        assert all(c & ~S for c in cuts)
        cuts.append(mask(W))
        stats[tag] += 1
        profiles[tuple(sorted(Counter(par[z] for z in A).values()))] += 1
        record(tag, val, A, W)
        scores = swap_scores(A, D)
        valid = np.ones(196, dtype=bool)
        valid[A] = False
        outside = np.flatnonzero(valid)
        neighborhood = scores[:, outside]
        stats["exact_swap_scores"] += neighborhood.size
        ix, iy = np.unravel_index(int(neighborhood.argmin()), neighborhood.shape)
        nv = int(neighborhood[ix, iy])
        if best_neighbor is None or nv < best_neighbor[0]:
            B = A.copy()
            B[ix] = int(outside[iy])
            check, wit = exact(B)
            assert int(check[14, 0]) == nv
            best_neighbor = (nv, sorted(xy[z] for z in B), sorted(xy[z] for z in wit))
        if nv == 0:
            raise AssertionError("fresh DP should already have printed a counterexample")
        if monotonic()-start > 250:
            return

        # Exact learned-clause filtering on the whole one-swap neighborhood.
        # A previous witness missing >=2 points cannot occur after one swap.
        allowed = np.broadcast_to(valid, scores.shape).copy()
        for C in cuts:
            missing = C & ~S
            if missing and missing & (missing-1):
                continue
            removable = [i for i, z in enumerate(A) if not (C >> z & 1)]
            if missing:
                allowed[removable, missing.bit_length()-1] = False
            else:
                allowed[removable, :] = False
        rs, ws = np.nonzero(allowed)
        if not len(rs):
            stats["no_legal_swap"] += 1
            return
        rank = scores[rs, ws]*1024+nrng.integers(0, 1024, len(rs))
        order = np.argsort(rank)[:160]
        skip = rng.randrange(4) if step % 5 == 4 else 0
        for j in order:
            B = A.copy()
            B[int(rs[j])] = int(ws[j])
            newtag = classify(B, require_new=far)
            if newtag is not None:
                if skip:
                    skip -= 1
                    continue
                A, tag, predicted = B, newtag, int(scores[rs[j], ws[j]])
                break
        else:
            stats["no_blind_move_in_shortlist"] += 1
            return

for run in range(100):
    if monotonic()-start > 250:
        break
    far = run % 3 != 0
    for attempt in range(120):
        A = root(attempt+run)
        S = mask(A)
        if any(C & ~S == 0 for C in cuts):
            continue
        tag = classify(A, require_new=far)
        if tag is not None:
            root_types[("outside-only" if far else "unrestricted", tag)] += 1
            walk(A, tag, far)
            break

print("Seed 140514, accepted starting sets:", dict(root_types))
print("Fresh blind-set DPs, all exact neighboring scores (with multiplicity), stops:", dict(stats))
print("Distinct learned zero-subset cuts:", len(set(cuts)), "blind parity profiles:", len(profiles))
for tag, result in sorted(minima.items()):
    print(tag, "minimum D14(0), actual 29-set, checked 14-subset:", result)
print("All neighborhoods: minimum D14(0), actual 29-set, checked 14-subset:", best_neighbor)
```
