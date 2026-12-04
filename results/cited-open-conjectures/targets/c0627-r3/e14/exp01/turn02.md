```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

def digits(n, r):
    return (np.arange(n)[:, None] // (3**np.arange(r)) % 3).astype(np.int16)

V = digits(2187, 7)
pw = 3**np.arange(7)
neg = ((-V % 3) @ pw).astype(np.int16)
add = np.zeros((2187, 2187), np.int16)
for j in range(7):
    add += (pw[j] * ((V[:, j, None] + V[:, j]) % 3)).astype(np.int16)

P = digits(9, 2)
gl = []
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c) % 3:
        gl.append(tuple(((P @ [[a,b],[c,d]] % 3) @ [1,3]).tolist()))

def reps(m):
    seen = set()
    for t in combinations_with_replacement(range(9), m):
        if t in seen:
            continue
        A = P[list(t)]
        if np.any(A.sum(axis=0) % 3):
            continue
        if np.min(np.count_nonzero((A @ P[1:].T) % 3, axis=0)) < 4:
            continue
        seen.update(tuple(sorted(p[i] for i in t)) for p in gl)
        yield t

def sites(t):
    m = len(t)
    A = P[list(t)].T
    for i,j in combinations(range(m), 2):
        a,b = A[0,[i,j]]
        c,d = A[1,[i,j]]
        det = (a*d-b*c) % 3
        if det:
            break
    rest = [k for k in range(m) if k not in (i,j)]
    F = np.vstack((np.zeros((1,m-3), np.int16), np.eye(m-3, dtype=np.int16)))
    D = np.empty((m,m-3), np.int16)
    D[rest] = F
    D[[i,j]] = (-det * np.array([[d,-b],[-c,a]]) @ A[:,rest] @ F) % 3
    assert not np.any(A @ D % 3)
    return D

def legal_additions(support, n):
    allowed = np.ones(n, bool)
    allowed[support] = False
    i,j = np.triu_indices(len(support), 1)
    allowed[neg[add[support[i],support[j]]]] = False
    return np.flatnonzero(allowed)

def total(indices):
    return int((V[indices].sum(axis=0) % 3) @ pw)

def dp(seq):
    f = np.zeros((22,2187), np.int64)
    f[0,0] = 1
    for i,v in enumerate(seq):
        k = min(i+1, 21)
        f[1:k+1] += f[:k][:,add[:,neg[v]]]
    assert all(int(f[k].sum()) == comb(len(seq), k) for k in (19,20,21))
    return f

# Rebuild the sole unresolved full-rank representative, with the same ordering as turn 1.
t = next(reps(10))
D = sites(t)
di = (D @ pw).astype(np.int16)
E = digits(3**10, 10)-1
E = E[E.sum(axis=1) == 0]
U = np.bincount((E @ D % 3) @ pw, minlength=2187) > 0
H = np.flatnonzero(~U)
corr = np.bincount(add[H[:,None],neg[H]].ravel(), minlength=2187)
graph = (~U[add]) & (corr[add[:,neg]] >= 11)
np.fill_diagonal(graph, False)
live = np.ones(2187, bool)
while True:
    new = live & (graph[:,live].sum(axis=1) >= 12)
    if np.array_equal(new, live):
        break
    live = new
verts = np.flatnonzero(live)
assert (len(H),len(verts)) == (56,81)
local = {int(v):i for i,v in enumerate(verts)}
adj = [sum(1 << int(j) for j in np.flatnonzero(graph[v,verts])) for v in verts]
third = [[1 << local[int(neg[add[u,v]])] if int(neg[add[u,v]]) in local else 0
          for v in verts] for u in verts]
stats = Counter()
extrema = [None,None]

def inspect(chosen):
    stats["cap_13_cliques"] += 1
    Y = verts[list(chosen)]
    c = add[total(di),total(Y)]
    X = add[Y,c]
    sup = np.r_[di,X]
    if len(set(map(int,sup))) != len(sup):
        return
    i,j = np.triu_indices(len(sup),1)
    if np.isin(neg[add[sup[i],sup[j]]],sup).any():
        return
    stats["legal_cores"] += 1
    f = dp(np.r_[di,di,X])
    val = int(f[21,0])
    extrema[0] = val if extrema[0] is None else min(extrema[0],val)
    extrema[1] = val if extrema[1] is None else max(extrema[1],val)
    if val:
        return
    stats["zero_cores"] += 1
    A = legal_additions(sup,2187)
    for i,a in enumerate(A):
        B = A[i+1:]
        B = B[~np.isin(neg[add[a,B]],sup)]
        counts = val + f[20,neg[a]] + f[20,neg[B]] + f[19,neg[add[a,B]]]
        stats["extension_pairs"] += len(B)
        for b in B[counts == 0]:
            seq = np.r_[di,di,X,a,b]
            assert dp(seq)[21,0] == 0
            print("COUNTEREXAMPLE r=7; doubled, singles, count:",
                  V[di].tolist(), V[np.r_[X,a,b]].tolist(), 0, flush=True)
            raise SystemExit

def search(chosen, cand):
    need = 13-len(chosen)
    if not need:
        inspect(chosen)
        return
    while cand.bit_count() >= need:
        bit = cand & -cand
        cand ^= bit
        i = bit.bit_length()-1
        tail = cand & adj[i]
        for j in chosen:
            tail &= ~third[i][j]
        search(chosen+(i,),tail)

print("rank7 residual relation columns, vertices, edges:", t,len(verts),
      sum(a.bit_count() for a in adj)//2, flush=True)
search((),(1<<len(verts))-1)
print("rank7 residual cap 13-cliques, legal cores, zero cores, min/max N21:",
      stats["cap_13_cliques"],stats["legal_cores"],stats["zero_cores"],extrema,flush=True)

# Rank-six ten-site caps: delete any site outside a chosen affine frame.
# Nine remaining sites have a two-dimensional affine-relation code.
# For the tenth site z the three possible signed coefficients give exactly
# U = B0 union (z+Bminus) union (-z+Bplus).
r6 = list(reps(9))
assert len(r6) == 56
F = digits(3**9,9)-1
sums = F.sum(axis=1)
holehist, unresolved = Counter(), []
ncases = 0
for idx,t in enumerate(r6):
    D = sites(t)
    di6 = (D @ pw[:6]).astype(np.int16)
    Z = legal_additions(di6,729)
    blocks = {}
    for s in (-1,0,1):
        ids = ((F[sums==s] @ D % 3) @ pw[:6])
        blocks[s] = np.bincount(ids,minlength=729) > 0
    covered = (blocks[0][None,:] | blocks[-1][add[neg[Z],:729]] |
               blocks[1][add[Z,:729]])
    nh = 729 - covered.sum(axis=1)
    ncases += len(Z)
    holehist.update(map(int,nh))
    for k in np.flatnonzero(nh >= 12):
        h = np.flatnonzero(~covered[k])
        co = np.bincount(add[h[:,None],neg[h]].ravel(),minlength=729)
        if np.count_nonzero(co[1:] >= 11) >= 12:
            unresolved.append((idx,int(Z[k]),len(h)))
print("rank6 spanning seeds, legal extensions, hole-size histogram:",
      len(r6),ncases,sorted(holehist.items()))
print("rank6 configurations still needing clique search:",len(unresolved),
      "first 20:",unresolved[:20])
```
