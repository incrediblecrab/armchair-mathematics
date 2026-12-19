```python
import time
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

start = time.monotonic()
M, U = 31, 1023
X = np.arange(1024, dtype=np.int16)
P = X[[i.bit_count() == 5 for i in range(1024)]]
T = np.array([[t for t in range(1024) if (t & int(s)) == t] for s in P],
             dtype=np.int16)
C = np.array([np.searchsorted(ts, X & s) for s, ts in zip(P, T)], dtype=np.int32)
C += 32 * np.arange(252, dtype=np.int32)[:, None]
G = csr_matrix(((X[:, None] & X) == X[:, None]) & (X[:, None] != X))
root = X[(((X & M) != X) & ((X & M) != M)) | (X == M)]
cells0 = (M, U ^ M)

@lru_cache(maxsize=2048)
def representatives(cells):
    ok = T != (P[:, None] & M)
    for b in cells:
        unused = (P[:, None] ^ T) & b
        ok &= (unused == 0) | ((T & b) < (unused & -unused))
    return ok

def split(cells, s, t):
    return tuple(sorted(x for b in cells for p in (U ^ s, s ^ t, t) if (x := b & p)))

def examine(a, cells, need_branch=True):
    g = G[a][:, a]
    p = maximum_bipartite_matching(g, perm_type="column")
    free = p < 0
    w = int(free.sum())
    if w <= 210:
        return w, 0, None
    l, gt = free.copy(), g.T.tocsr()
    while True:
        r = gt @ l
        ll = free | r[p]
        if np.array_equal(l, ll):
            break
        l = ll
    A = a[l & ~r]
    assert len(A) == w and M in A
    counts = np.bincount(C[:, A].ravel(), minlength=8064).reshape(252,32)
    shattered = counts.all(axis=1)
    h = int(shattered.sum())
    if not h:
        f = [M] + [int(x) for x in A if x != M][:210]
        assert len(set(f)) == 211
        assert all(x == y or x & y != x for x in f for y in f)
        cert = []
        for s, ts in zip(P.tolist(), T.tolist()):
            realized = {s & x for x in f}
            cert.append((s, next(t for t in ts if t not in realized)))
        print("COUNTEREXAMPLE masks with bit 0 = element 1:", f, flush=True)
        print("Missing traces (probe,trace):", cert, flush=True)
        raise SystemExit
    if not need_branch:
        return w, h, None
    ok = representatives(cells)
    score = np.where(ok, np.exp2(-np.minimum(counts, 40)/5), 0).sum(axis=1)
    i = int(np.argmin(np.where(shattered, score, np.inf)))
    return w, h, (int(P[i]), T[i,ok[i]].tolist())

# Diagnose an unavoidable part of this same branch tree. An orientation H
# chooses one middle set from each complementary pair and always chooses M.
# On any probe exactly one of its full and empty traces is missing from H.
pairs = {(min(s, U ^ s), max(s, U ^ s)) for s in P.tolist()}
assert len(pairs) == 126 and len(P) == 252
for s in P.tolist():
    assert P[(P & s) == s].tolist() == [s]
    assert P[(P & s) == 0].tolist() == [U ^ s]
orientations = 2**125

def endchildren(a, cells, br, fixed):
    s, ts = br
    out = []
    for t in ts:
        if t not in (0, s):
            continue
        lost = s if t == s else U ^ s
        if lost == M or (U ^ lost) in fixed:
            continue
        f = fixed | {lost}
        child = a[(a & s) != t]
        weight = 1 << (126-len(f))
        out.append((child, split(cells,s,t), f, weight, t))
    assert sum(o[3] for o in out) == 1 << (126-len(fixed))
    return out

levels = [Counter() for _ in range(14)]
def endpoints(a, cells, fixed, depth):
    w,h,br = examine(a,cells,depth < 13)
    mass = 1 << (126-len(fixed))
    v = levels[depth]
    v["nodes"] += 1
    v["mass"] += mass
    v["minwidth"] = min(w,v.get("minwidth",w))
    v["maxwidth"] = max(w,v.get("maxwidth",w))
    assert w >= 252-depth and h > 0
    if depth < 13:
        for aa,cc,ff,_,_ in endchildren(a,cells,br,fixed):
            endpoints(aa,cc,ff,depth+1)

endpoints(root,cells0,frozenset({U^M}),0)
for i,v in enumerate(levels):
    assert v["mass"] == orientations
    if i in (0,1,5,9,13):
        print("Extreme-trace paths, depth",i,"nodes",v["nodes"],"width range",
              (v["minwidth"],v["maxwidth"]),"orientation mass",v["mass"],flush=True)

# Follow one actual extreme-only path all the way to its width certificate.
a,cells,fixed = root,cells0,frozenset({U^M})
path = []
while True:
    w,h,br = examine(a,cells)
    if w <= 210:
        break
    s,_ = br
    opts = endchildren(a,cells,br,fixed)
    a,cells,fixed,_,t = min(opts,key=lambda o:(-len(o[2]),o[4]))
    path.append((s,t))
middle_remaining = len(set(P.tolist()).intersection(a.tolist()))
print("One terminal extreme path: depth",len(path),"width",w,
      "remaining middle sets",middle_remaining,"orientations covered",1<<(126-len(fixed)),
      "path",path,flush=True)

# At a width-pruned extreme leaf at least 42 distinct middle sets have been
# lost, fixing at least 41 otherwise free orientation bits. The within-cell
# representatives never merge the full and empty choices on a fixed probe.
need = len(P)-comb(10,4)
leaves = 1 << (need-1)
group = factorial(5)**2
print("Orientation-count lower bound if rejecting by width alone:",
      "middle losses required",need,"unmerged extreme leaves >=",leaves,
      "even modulo all M-fixing coordinate permutations >=", (leaves+group-1)//group,
      flush=True)

# Full (not extreme-only) fifth-depth census. A clock cutoff is never a prune.
hist, liveh = Counter(), Counter()
complete = True
def census(a,cells,d):
    global complete
    if time.monotonic()-start >= 275:
        complete = False
        return
    w,h,br = examine(a,cells,d<5)
    if d == 5:
        hist[w] += 1
        if h:
            liveh[h] += 1
    elif br is not None:
        s,ts = br
        for t in ts:
            census(a[(a&s)!=t],split(cells,s,t),d+1)
            if not complete:
                return

census(root,cells0,0)
print("Depth 5 complete", complete, "visited", sum(hist.values()),
      "pruned",sum(v for k,v in hist.items() if k<=210),
      "live",sum(liveh.values()),"live shattered range",
      (min(liveh),max(liveh)) if liveh else None,
      "exact width histogram",sorted(hist.items()),flush=True)
```
