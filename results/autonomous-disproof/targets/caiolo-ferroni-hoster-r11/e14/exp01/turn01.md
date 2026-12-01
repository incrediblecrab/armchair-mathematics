```python
import itertools as it
import math
import os
import tempfile
from collections import Counter
from functools import cache

import networkx as nx
import numpy as np

work = tempfile.mkdtemp(prefix="gain7_")
print("workspace:", work, flush=True)
ms = np.arange(2, 9, dtype=np.int64)
atlas = nx.graph_atlas_g()
graphs = [[g for g in atlas if len(g) == n] for n in range(8)]
edges = [list(it.combinations(range(n), 2)) for n in range(8)]
codes, ids, witness, perms, autos = {}, {}, {}, {}, {}
for n in range(1, 8):
    lookup = np.zeros((n, n), dtype=np.int32)
    for j, (u, v) in enumerate(edges[n]):
        lookup[u, v] = lookup[v, u] = 1 << j
    p = np.array(list(it.permutations(range(n))), dtype=np.int16)
    perms[n] = p
    images = [lookup[p[:, u], p[:, v]] for u, v in edges[n]]
    ids[n] = np.full(1 << len(edges[n]), -1, dtype=np.int16)
    if n < 7:
        witness[n] = np.zeros(len(ids[n]), dtype=np.int16)
    codes[n], autos[n] = [], []
    for gi, g in enumerate(graphs[n]):
        code = sum(int(lookup[u, v]) for u, v in g.edges)
        orb = np.zeros(len(p), dtype=np.int32)
        for j, col in enumerate(images):
            if code >> j & 1:
                orb += col
        ids[n][orb] = gi
        if n < 7:
            witness[n][orb] = np.arange(len(p), dtype=np.int16)
        codes[n].append(code)
        if n == 7:
            autos[n].append(p[orb == code])
    assert ids[n].min() >= 0

def dim(r):
    return 1 << max(0, r - 1)

@cache
def product_tensor(a, b):
    # Flag f-vector of a Cartesian product: project each chain to weak chains.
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

# Theorem 4.9, with flag h obtained by inclusion-exclusion from flag f.
W = np.zeros((4, 64), dtype=np.int64)
for S in range(32):
    if S & (S << 1):
        continue
    D = 63 ^ S
    for U in range(64):
        if U & ~D == 0:
            W[S.bit_count(), U] += (-1)**((D ^ U).bit_count())

@cache
def sub_templates(n):
    epos = {e:i for i,e in enumerate(edges[n])}
    result = []
    for S in range(1 << n):
        V = tuple(i for i in range(n) if S >> i & 1)
        bits = tuple(1 << epos[e] for e in it.combinations(V, 2))
        result.append((V, bits))
    return result

def restrictions(n, gi):
    e = codes[n][gi]
    out = [(0, ())]
    for V, bits in sub_templates(n)[1:-1]:
        a = len(V)
        loc = sum(1 << j for j, bit in enumerate(bits) if e & bit)
        rep = int(ids[a][loc])
        order = perms[a][witness[a][loc]]
        out.append((rep, tuple(V[i] for i in order)))
    return out + [(gi, tuple(range(n)))]

@cache
def mark_projection(n, V):
    masks = np.arange(1 << n, dtype=np.int16)
    result = np.zeros_like(masks)
    for i, v in enumerate(V):
        result |= ((masks >> v) & 1) << i
    return result

def equality_masks(n):
    partitions = [()]
    for v in range(n):
        partitions = [q for p in partitions for q in
                      [p + (1 << v,)] +
                      [p[:j] + (p[j] | (1 << v),) + p[j+1:] for j in range(len(p))]]
    masks = [[] for _ in range(n+1)]
    for p in partitions:
        e = sum(1 << j for j, (u,v) in enumerate(edges[n])
                if any((s >> u) & (s >> v) & 1 for s in p))
        masks[len(p)].append(e)
    return [np.array(a, dtype=np.int32) for a in masks]

# P[k] sums lower-interval flag vectors over partitions into k balanced blocks.
# kind=0 is the ordinary graphic calculation; kind=1 includes all phase lifts.
P = [{}, {}]

@cache
def block_products(kind, a, ga, b, gb):
    left = P[kind][a, ga][1]
    return tuple(np.einsum('qij,iv,jv->qv', product_tensor(a-1, b-k),
                           left, P[kind][b, gb][k])
                 for k in range(1, b+1))

def multiple_blocks(n, kind, splits):
    nv = 1 if kind == 0 else len(ms)
    out = [None] + [np.zeros((dim(n-k), nv), dtype=np.int64) for k in range(1,n+1)]
    for key, cnt in splits.items():
        for k, term in enumerate(block_products(kind, *key), 2):
            out[k] += cnt * term
    return out

R = {(0,0): np.ones((1,1,len(ms)), dtype=np.int64)}
@cache
def zero_split(a, ga, b, gb):
    n = a+b
    ans = np.zeros((1 << a, 4 if n == 7 else dim(n), len(ms)), dtype=np.int64)
    for k in range(1,b+1):
        d = n-k
        if not d:
            continue
        sl = slice(1 << (d-1), 1 << d)
        C = product_tensor(a, b-k)
        if n == 7:
            C = np.einsum('ut,tij->uij', W[:, sl], C)
        mult = np.einsum('qij,jv->qiv', C, P[1][b, gb][k])
        val = np.einsum('miv,qiv->mqv', R[a,ga], mult)
        if n == 7:
            ans += val
        else:
            ans[:, sl] += val
    return ans

def mark_reps(gi):
    pp = autos[7][gi]
    w = np.arange(128, dtype=np.int16)[:, None]
    images = np.zeros((128,len(pp)), dtype=np.int16)
    for i in range(7):
        images |= ((w >> i) & 1) << pp[:,i]
    return np.flatnonzero(images.min(axis=1) == w[:,0])

all_keys, all_values = [], []
lifts = np.array([np.prod([ms-j for j in range(1,k)], axis=0, dtype=np.int64)
                  if k >= 2 else np.ones_like(ms) for k in range(8)])
for n in range(1,8):
    full = (1 << n)-1
    eq = equality_masks(n)
    details = []
    for gi, g in enumerate(graphs[n]):
        rr = restrictions(n, gi)
        splits = Counter((S.bit_count(),rr[S][0],n-S.bit_count(),rr[full^S][0])
                         for S in range(1,full,2))
        details.append((rr,splits))
        A = multiple_blocks(n,0,splits)
        if nx.is_connected(g):
            A[1][0] = 1
            for k in range(2,n):
                d = n-k
                A[1][1 << (d-1):1 << d] = A[k]
        P[0][n,gi] = A
    graphic = np.stack([P[0][n,gi][1][:,0] for gi in range(len(graphs[n]))])
    for gi, (rr,splits) in enumerate(details):
        e = codes[n][gi]
        A = multiple_blocks(n,1,splits)
        by_classes = np.stack([graphic[ids[n][e | eq[k]]].sum(axis=0)
                               for k in range(1,n+1)])
        A[1] = by_classes.T @ lifts[1:n+1]
        P[1][n,gi] = A

        q = 4 if n == 7 else dim(n)
        F = np.zeros((1 << n,q,len(ms)), dtype=np.int64)
        if n == 7:
            F += W[:,0][None,:,None]
        else:
            F[:,0] = 1
        for Z in range(full):
            ga, V = rr[Z]
            gb = rr[full^Z][0]
            term = zero_split(len(V),ga,n-len(V),gb)
            F += term[mark_projection(n,V)]
        if e == 0:
            F[0] = 0  # No full edge and no mark: Z=V cannot be a zero block.
        if n < 7:
            R[n,gi] = F
        else:
            reps = mark_reps(gi)
            if e == 0:
                assert np.all(F[127] == np.array([5040,147518,416724,85680])[:,None])
                reps = reps[reps != 0]
            all_keys.extend((e,int(w)) for w in reps)
            all_values.append(F[reps])
            if gi % 256 == 0:
                print("order 7 graph", gi, "rank-7 orbits so far", len(all_keys), flush=True)
    print("finished order", n, "supports", len(graphs[n]), flush=True)

keys = np.asarray(all_keys, dtype=np.int32)
values = np.concatenate(all_values)
path = os.path.join(work,"gamma.npz")
np.savez(path, keys=keys, values=values)
print("saved", path, "shape", values.shape, "unmarked", int((keys[:,1]==0).sum()))
print("m=2 minima", values[:,:,0].min(axis=0).tolist())
print("one full edge, unmarked, gamma at m=2,...,8:",
      values[(keys[:,1]==0) & np.array([int(e).bit_count()==1 for e in keys[:,0]])].tolist())
```
