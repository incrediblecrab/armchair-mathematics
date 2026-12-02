```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from random import Random
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
N = 251596800
rng = Random(416)
mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
inv = np.array([0,1,3,2], dtype=np.uint8)

# Natural six-dimensional G2(4) module, in the weight basis
# (u1,u2,u3,v1,v2,v3) of weights (e1,e2,e3,-e1,-e2,-e3).
V = np.array([v for v in product(range(4), repeat=6)
              if next((x for x in v if x), 0) == 1], dtype=np.uint8)
weights = 4**np.arange(6)
lookup = np.full(4096, -1, dtype=np.intp)
lookup[V @ weights] = np.arange(len(V))

def project(Y):
    lead = Y[np.arange(len(Y)), (Y != 0).argmax(axis=1)]
    p = lookup[mul[inv[lead, None], Y] @ weights]
    assert np.array_equal(np.sort(p), np.arange(len(V)))
    return p

roots = [project(V[:, j]) for j in ([1,2,0,4,5,3], [1,0,2,4,3,5],
                                      [3,4,5,0,1,2])]
for t in (1, 2):
    Y = V.copy()
    Y[:,0] ^= mul[t, V[:,1]]
    Y[:,4] ^= mul[t, V[:,3]]
    roots.append(project(Y))
    Y = V.copy()
    Y[:,5] ^= mul[t, V[:,1]]
    Y[:,4] ^= mul[t, V[:,2]]
    Y[:,0] ^= mul[mul[t,t], V[:,3]]
    roots.append(project(Y))

def word(gs):
    p = np.arange(len(gs[0]))
    for _ in range(rng.randrange(64, 97)):
        p = gs[rng.randrange(len(gs))][p]
    return p

# Recover the 416-point representation up to relabelling. A J2-orbit
# S on projective points has 416 translates; double-counting incidence
# gives 1365 | 416*|S|. Reject sets as soon as a 417th translate appears.
def translates(mask):
    queue = [mask]
    index = {mask.tobytes(): 0}
    rows = []
    for s in queue:
        row = []
        for g in roots:
            u = s[g]
            key = u.tobytes()
            if key not in index:
                if len(queue) == 416:
                    return None
                index[key] = len(queue)
                queue.append(u)
            row.append(index[key])
        rows.append(row)
    if len(queue) == 416:
        return np.array(rows, dtype=np.intp).T.copy()

n = len(V)
indptr = np.arange(0, 2*n+1, 2, dtype=np.int32)
ones = np.ones(2*n, dtype=np.uint8)
for trial in range(1, 10001):
    edges = np.column_stack((word(roots), word(roots))).astype(np.int32).ravel()
    graph = csr_matrix((ones, edges, indptr), shape=(n,n))
    k, labels = connected_components(graph, directed=False)
    sizes = np.bincount(labels)
    if k > 1 and np.all((416*sizes) % n == 0):
        gens = translates(labels == sizes.argmin())
        if gens is not None:
            break
else:
    raise RuntimeError("No index-416 set stabilizer found")
print("416-point action found at trial", trial, "projective suborbits", sizes.tolist(),
      flush=True)

I = np.arange(416)
G = PermutationGroup([Permutation(p.tolist()) for p in gens])
base, strong = G.schreier_sims_incremental(base=[0])
assert G.order() == N
hgens = [p for p in strong if p(0) == 0 and not p.is_identity]
H = PermutationGroup(hgens)
assert H.order() == 604800
ha = [np.array(p.array_form) for p in hgens]

def transversal(gs, b):
    T = {b: I}
    queue = [b]
    for x in queue:
        for p in gs:
            y = int(p[x])
            if y not in T:
                T[y] = p[T[x]]
                queue.append(y)
    return T

T = transversal(gens, 0)
assert len(T) == 416
Ti = {x: np.argsort(t) for x,t in T.items()}
pairs = {}
remaining = set(range(1,416))
while remaining:
    w = min(remaining)
    U = transversal(ha, w)
    remaining.difference_update(U)
    _, hs = H.schreier_sims_incremental(base=[w])
    K = PermutationGroup([p for p in hs if p(w) == w and not p.is_identity])
    A = np.array(list(K.generate_schreier_sims(af=True)), dtype=np.int16).T.copy()
    assert len(U)*A.shape[1] == 604800
    for z in U:
        pairs[z] = (w, U, A)
assert sorted({len(U) for w,U,A in pairs.values()}) == [100,315]

# Exact fixed-point histogram, without any assumptions about fusion.
# Enumerate H, then double-count (element, fixed letter).
w, U, A = pairs[1]
freq = np.zeros(417, dtype=np.int64)
for s in U.values():
    f = (A == np.argsort(s)[:,None]).sum(axis=0)
    freq += np.bincount(f, minlength=417)
assert freq[0] == 0 and freq.sum() == 604800
hist = {}
for f in np.flatnonzero(freq):
    q, r = divmod(416*int(freq[f]), int(f))
    assert r == 0
    hist[int(f)] = q
hist[0] = N - sum(hist.values())
delta = Fraction(hist[0], N)
print("fixed letters : number of G-elements", sorted(hist.items()), flush=True)
print("derangements", hist[0], "/", N, "=", delta,
      "; excess over 89/325 =", delta-Fraction(89,325), flush=True)

# Count transporters c with c*g = h*c. Normalize g so that g(0)=w.
# Once c(0)=x is chosen, c(w)=h(x) is forced, leaving one coset of
# K=G_{0,w}. Two group elements agree iff they agree on the base.
def normalize(g):
    i = int(np.flatnonzero(g != I)[0])
    g = Ti[i][g[T[i]]]
    w, U, A = pairs[int(g[0])]
    s = U[int(g[0])]
    return np.argsort(s)[g[s]]

def transport(g, h, first_only):
    w, U, A = pairs[int(g[0])]
    tests = list(dict.fromkeys([w] + list(base)))
    tests = [b for b in tests if b != 0 and not (b == w and g[w] == 0)]
    total = 0
    for x, t in T.items():
        z = int(Ti[x][h[x]])
        if z not in U:
            continue
        p = t[U[z]]
        hp = np.argsort(p)[h[p]]
        ix = None
        for b in tests:
            lhs, rhs = A[g[b]], A[b]
            if ix is None:
                ix = np.flatnonzero(lhs == hp[rhs])
            else:
                ix = ix[lhs[ix] == hp[rhs[ix]]]
            if not len(ix):
                break
        count = A.shape[1] if ix is None else len(ix)
        if count and first_only:
            return 1
        total += count
    return total

def cycle_type(p):
    seen = bytearray(416)
    lengths = []
    for i in range(416):
        if not seen[i]:
            j, k = i, 0
            while not seen[j]:
                seen[j] = 1
                j, k = int(p[j]), k+1
            lengths.append(k)
    return tuple(sorted(Counter(lengths).items()))

rng.seed(2416)
left = hist.copy()
left[416] -= 1
buckets = {}
rows = [(1,416,N,1)]
for trial in range(1, 20001):
    if not any(left.values()) or monotonic()-start > 267:
        break
    a = word(gens)
    order = lcm(*(d for d,m in cycle_type(a)))
    g = I
    for e in range(1, order):
        g = a[g]
        f = int(np.count_nonzero(g == I))
        if not left[f]:
            continue
        key = cycle_type(g)
        reps = buckets.setdefault(key, [])
        if any(transport(h, g, True) for h in reps):
            continue
        h = normalize(g)
        c = transport(h, h, False)
        assert c > 0 and N % c == 0
        size = N//c
        left[f] -= size
        assert left[f] >= 0
        reps.append(h)
        rows.append((lcm(*(d for d,m in key)), f, c, size))
print("class rows (order, fixed letters, centralizer, size):", sorted(rows))
print("unaccounted class mass by fixed count:", {f:v for f,v in left.items() if v})
if not any(left.values()):
    assert sum(s for o,f,c,s in rows if not f) == hist[0]
    extra = sum(s for o,f,c,s in rows if f == 0 and o not in (13,21))
    print("zero-class mass outside orders 13 and 21:", Fraction(extra,N),
          "; cutoff:", Fraction(13,525))
```
