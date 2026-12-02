```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb
import networkx as nx
import numpy as np
import sympy as sp

ms = np.arange(2, 9, dtype=np.int64)
atlas = nx.graph_atlas_g()
graphs = {n: [g for g in atlas if len(g) == n] for n in range(1, 8)}
edges = {n: list(combinations(range(n), 2)) for n in graphs}
ids, witness, perms, codes, autos = {}, {}, {}, {}, []
for n in graphs:
    p = perms[n] = np.array(list(permutations(range(n))), dtype=np.int16)
    lookup = np.zeros((n, n), dtype=np.int32)
    for j, (u, v) in enumerate(edges[n]):
        lookup[u, v] = lookup[v, u] = 1 << j
    image = [lookup[p[:, u], p[:, v]] for u, v in edges[n]]
    ids[n] = np.full(1 << len(image), -1, dtype=np.int16)
    if n < 7:
        witness[n] = np.zeros(len(ids[n]), dtype=np.int16)
    codes[n] = []
    for gi, g in enumerate(graphs[n]):
        e = sum(int(lookup[u, v]) for u, v in g.edges)
        orb = np.zeros(len(p), dtype=np.int32)
        for j, col in enumerate(image):
            if e >> j & 1:
                orb += col
        ids[n][orb] = gi
        if n < 7:
            witness[n][orb] = np.arange(len(p), dtype=np.int16)
        else:
            autos.append(p[orb == e])
        codes[n].append(e)
    assert ids[n].min() >= 0

def dim(r):
    return 1 << max(0, r-1)

@cache
def tensor(a, b):
    # Project flags in a product to weak flags in its two factors.
    C = np.zeros((dim(a+b), dim(a), dim(b)), dtype=np.int64)
    for mask in range(dim(a+b)):
        levels = [i for i in range(1, a+b) if mask >> (i-1) & 1]
        def extend(h, oldi, oldj, I, J):
            if h == len(levels):
                C[mask, I, J] += 1
                return
            s = levels[h]
            for i in range(max(oldi, s-b), min(a, s-oldj)+1):
                j = s-i
                extend(h+1, i, j, I | ((1 << (i-1)) if 0 < i < a else 0),
                       J | ((1 << (j-1)) if 0 < j < b else 0))
        extend(0, 0, 0, 0, 0)
    return C

# Expand K^{-1}B by the interior ranks of a chain. Its final factor
# is B_d-K_d (the two choices of whether the K-chain includes the top).
W = np.zeros((4, 64), dtype=np.int64)
for mask in range(64):
    h = np.array([1], dtype=np.int64)
    old = 0
    for i in range(1, 7):
        if mask >> (i-1) & 1:
            d = i-old
            h = np.convolve(h, np.full(d+1, (-1)**(d+1), dtype=np.int64))
            old = i
    d = 7-old
    h = np.convolve(h, np.full(d, (-1)**(d+1), dtype=np.int64))
    for k in range(4):
        W[k, mask] = h[k]
        for j in range(7-2*k):
            h[j+k] -= W[k, mask]*comb(6-2*k, j)
    assert not h.any()

@cache
def templates(n):
    pos = {e: j for j, e in enumerate(edges[n])}
    out = []
    for S in range(1 << n):
        V = tuple(i for i in range(n) if S >> i & 1)
        out.append((V, tuple(1 << pos[e] for e in combinations(V, 2))))
    return out

def restrictions(n, gi):
    e = codes[n][gi]
    rr = [(0, ())]
    for V, bits in templates(n)[1:-1]:
        a = len(V)
        loc = sum(1 << j for j, bit in enumerate(bits) if e & bit)
        order = perms[a][witness[a][loc]]
        rr.append((int(ids[a][loc]), tuple(V[i] for i in order)))
    return rr + [(gi, tuple(range(n)))]

@cache
def project(n, V):
    masks = np.arange(1 << n, dtype=np.int16)
    out = np.zeros_like(masks)
    for i, v in enumerate(V):
        out |= ((masks >> v) & 1) << i
    return out

def equality_masks(n):
    parts = [()]
    for v in range(n):
        parts = [q for p in parts for q in [p+(1 << v,)] +
                 [p[:j]+(p[j] | (1 << v),)+p[j+1:] for j in range(len(p))]]
    masks = [[] for _ in range(n+1)]
    for p in parts:
        masks[len(p)].append(sum(1 << j for j, (u, v) in enumerate(edges[n])
                                 if any((s >> u) & (s >> v) & 1 for s in p)))
    return [np.array(a, dtype=np.int32) for a in masks]

# P[kind][n,g][k] sums lower-interval flags over k balanced blocks.
# kind=0 is an ordinary graph; kind=1 includes all phase lifts.
P = [{}, {}]
@cache
def products(kind, a, ga, b, gb):
    return tuple(np.einsum('qij,iv,jv->qv', tensor(a-1, b-k),
                           P[kind][a, ga][1], P[kind][b, gb][k])
                 for k in range(1, b+1))

def blocks(n, kind, splits):
    nv = 7 if kind else 1
    A = [None]+[np.zeros((dim(n-k), nv), dtype=np.int64) for k in range(1,n+1)]
    for key, cnt in splits.items():
        for k, term in enumerate(products(kind, *key), 2):
            A[k] += cnt*term
    return A

# R is zero for a nonempty inadmissible zero block, not a rank-deficient
# substitute. R[0,0] is the genuine empty factor.
R = {(0, 0): np.ones((1, 1, 7), dtype=np.int64)}
@cache
def zero_split(a, ga, b, gb):
    n = a+b
    ans = np.zeros((1 << a, 4 if n == 7 else dim(n), 7), dtype=np.int64)
    for k in range(1, b+1):
        d = n-k
        if not d:
            continue
        sl = slice(1 << (d-1), 1 << d)
        C = tensor(a, b-k)
        if n == 7:
            C = np.einsum('ut,tij->uij', W[:, sl], C)
        mult = np.einsum('qij,jv->qiv', C, P[1][b, gb][k])
        val = np.einsum('miv,qiv->mqv', R[a, ga], mult)
        if n == 7:
            ans += val
        else:
            ans[:, sl] += val
    return ans

def mark_reps(gi):
    pp = autos[gi]
    w = np.arange(128, dtype=np.int16)[:, None]
    im = np.zeros((128, len(pp)), dtype=np.int16)
    for i in range(7):
        im |= ((w >> i) & 1) << pp[:, i]
    return np.flatnonzero(im.min(axis=1) == w[:, 0])

lift = np.ones((8, 7), dtype=np.int64)
for k in range(2, 8):
    lift[k] = lift[k-1]*(ms-k+1)

keys, vals = [], []
for n in range(1, 8):
    full = (1 << n)-1
    eq = equality_masks(n)
    details = []
    for gi, g in enumerate(graphs[n]):
        rr = restrictions(n, gi)
        splits = Counter((S.bit_count(), rr[S][0], n-S.bit_count(), rr[full^S][0])
                         for S in range(1, full, 2))
        details.append((rr, splits))
        A = blocks(n, 0, splits)
        if nx.is_connected(g):
            A[1][0] = 1
            for k in range(2, n):
                d = n-k
                A[1][1 << (d-1):1 << d] = A[k]
        P[0][n, gi] = A
    graphic = np.stack([P[0][n, gi][1][:, 0] for gi in range(len(graphs[n]))])
    for gi, (rr, splits) in enumerate(details):
        e = codes[n][gi]
        A = blocks(n, 1, splits)
        byclass = np.stack([graphic[ids[n][e | eq[k]]].sum(axis=0)
                            for k in range(1, n+1)])
        A[1] = byclass.T @ lift[1:n+1]
        P[1][n, gi] = A
        F = np.zeros((1 << n, 4 if n == 7 else dim(n), 7), dtype=np.int64)
        if n == 7:
            F += W[:, 0][None, :, None]
        else:
            F[:, 0] = 1
        for Z in range(full):
            ga, V = rr[Z]
            F += zero_split(len(V), ga, n-len(V), rr[full^Z][0])[project(n, V)]
        if e == 0:
            F[0] = 0
        if n < 7:
            R[n, gi] = F
        else:
            reps = mark_reps(gi)
            if not e:
                assert np.all(F[127] == np.array([5040,147518,416724,85680])[:,None])
                reps = reps[reps != 0]
            keys.extend((e, int(w)) for w in reps)
            vals.append(F[reps])
    print("finished vertex count", n, "supports", len(graphs[n]), flush=True)

# The phase-bearing maximal balanced blocks of a chain are disjoint.
# Their total translation-normalized lift degree is at most 7-1.
# Thus seven values determine the entire polynomial, even at small m.
Y = np.concatenate(vals)
del vals
T = np.array((720*sp.Matrix([[i**j for j in range(7)] for i in range(7)]).inv()).T,
             dtype=np.int64)
assert int(abs(Y).max())*int(abs(T).sum(axis=0).max()) < 2**63
G = Y @ T
assert not (G % 720).any()
G //= 720
keys = np.asarray(keys, dtype=np.int32)
assert (keys[:,1] == 0).sum() == 1043
assert sum(len(p) and 5040//len(p) for p in autos) == 2**21

def evalp(p, x):
    v = 0
    for c in reversed(p):
        v = v*x+c
    return v

def disc(u, v, w, z):
    return w*w*(v*v-4*w*u) + z*(18*w*v*u-4*v**3-27*z*u*u)

# Exact Kronecker substitution. Twice the l1-bound on Delta is below
# the radix, so balanced digit decoding recovers every signed coefficient.
bits = (108*(7*int(abs(G).max()))**4+1).bit_length()
base = 1 << bits
def unpack(v):
    a = []
    while v:
        c = v & (base-1)
        if c >= base//2:
            c -= base
        a.append(c)
        v = (v-c) >> bits
    return a or [0]

def strict(p):
    return p[0] > 0 and min(p) >= 0

t = sp.symbols("t")
def rootcells(p):
    if not any(p[1:]):
        return []
    f = sp.Poly.from_list(list(reversed(p)), gens=t)
    return f.intervals(eps=sp.Rational(1, 4), inf=0)

for marked in (False, True):
    ix = np.flatnonzero((keys[:,1] != 0) == marked)
    stats = Counter()
    best = None
    sepmin = [None]*4
    first_exception = None
    for i in ix:
        g = G[i].tolist()
        u, v, w, z = [evalp(p, base) for p in g]
        D = unpack(disc(u, v, w, z))
        assert len(D) <= 25
        if best is None or D[0] < best[0]:
            best = (D[0], tuple(map(int,keys[i])), Y[i,:,0].tolist())
        stats["families"] += 1
        stats["strict shifted discriminant"] += int(strict(D))
        stats["strict shifted leading coefficient"] += int(strict(g[3]))
        stats["all four shifted gamma coefficients strict"] += int(all(map(strict,g)))
        sep = [g[0], [-1000*a+100*b-10*c+d for a,b,c,d in zip(*g)],
               [a-b+c-d for a,b,c,d in zip(*g)], g[3]]
        if all(map(strict,sep)):
            stats["common separators -1 and -1/10"] += 1
        for j, p in enumerate(sep):
            if sepmin[j] is None or p[0] < sepmin[j]:
                sepmin[j] = p[0]
        if strict(D) and strict(g[3]):
            # At integral parameters gamma is nonnegative by Theorem 4.9.
            continue
        if all(map(strict,sep)):
            continue
        # Exact exceptional cells, including integer collisions/degree drops.
        stats["isolation fallbacks"] += 1
        relevant = [D, g[3]]
        if not any(g[3]):
            relevant.append(unpack(v*v-4*w*u))
        tests = {0}
        for p in relevant:
            for (lo, hi), mult in rootcells(p):
                tests.update(max(0, int(lo)+j) for j in (-1,0,1,2))
        for s in sorted(tests):
            a,b,c,d = [evalp(p,s) for p in g]
            assert min(a,b,c,d) >= 0 and a > 0
            ok = disc(a,b,c,d) >= 0 if d else b*b-4*a*c >= 0
            if not ok:
                e,mark = map(int,keys[i])
                first_exception = ([uv for j,uv in enumerate(edges[7]) if e >> j & 1],
                                   [j for j in range(7) if mark >> j & 1],
                                   s+2, (a,b,c,d))
                break
        if first_exception:
            break
    print("MARKED" if marked else "UNMARKED", dict(stats), flush=True)
    print("minimum Delta(2), (edge mask,mark mask), Gamma at m=2:", best)
    print("m=2 minima for Gamma(0), -1000Gamma(-1/10), Gamma(-1), [y^3]:", sepmin)
    print("candidate requiring independent convolution:", first_exception, flush=True)

one = next(i for i,(e,w) in enumerate(keys) if int(e).bit_count()==1 and w==0)
print("one full edge, no marks; rows [y^j]Gamma in ascending powers of m-2:",
      G[one].tolist())
```
