```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb, prod
import hashlib
import struct
import numpy as np
import networkx as nx

d = np.array([29, 1, 2, 1, 29], dtype=np.int16)
shape = tuple(int(k) + 1 for k in d)
X = np.array(list(product(*(range(k) for k in shape))), dtype=np.int16)
W = np.array([prod(comb(int(k), int(j)) for k, j in zip(d, x)) for x in X],
             dtype=np.int64)
assert len(X) == 10800 and int(W.sum()) == 2**62

def katona(m):
    e = (m - 12) % 2
    return 2**e * sum(comb(m-e, j) for j in range((m-e-12)//2 + 1))

bench = {m: katona(m)*katona(62-m) for m in range(12, 51)}
P = max(bench.values())
print("benchmark, maximizing cuts:", P, [m for m in bench if bench[m] == P])

def minima(x, Y):
    s = x + Y - d
    return np.maximum(s, 0).sum(axis=-1), np.maximum(-s, 0).sum(axis=-1)

def compatible(x, Y):
    i, o = minima(x, Y)
    return (i >= 12) & (o >= 12)

a, b, c, u, v = X.T
A = (a+b >= 21) & (c+u+v <= 10)
B = (a+b+c >= 22) & (u+v <= 9)
C, L, R = (np.flatnonzero(z) for z in (A&B, A&~B, B&~A))
U = np.concatenate((C, L, R))
outs = np.flatnonzero(~(A|B) & compatible(X, X)).tolist()
assert int(W[A].sum()) == int(W[B].sum()) == P
print("common, left-only, right-only, eligible outsiders:", len(C), len(L), len(R), len(outs))

# Merge vertices having identical cross-conflict neighborhoods; after forcing,
# the capacity of a merged vertex is just the weight of its surviving members.
cross = np.array([~compatible(X[i], X[R]) for i in L])
def twins(rows):
    _, reps, groups = np.unique(rows, axis=0, return_index=True, return_inverse=True)
    return reps, groups.ravel()
il, gl = twins(cross)
ir, gr = twins(cross.T)
nl, nr = len(il), len(ir)
group = np.concatenate((np.zeros(len(C), dtype=int), 1+gl, 1+nl+gr))
Gsize = 1+nl+nr
reduced = cross[np.ix_(il, ir)]
assert np.array_equal(reduced[gl[:, None], gr[None, :]], cross)
edges = [(1+int(i), 1+nl+int(j), P+1) for i, j in np.argwhere(reduced)]
survives = {i: compatible(X[i], X[U]) for i in outs}
mirror = np.ravel_multi_index((d-X[:, ::-1]).T, shape).tolist()
print("cross-conflicts, reduced side sizes and edges:", int(cross.sum()), nl, nr, len(edges))

@lru_cache(None)
def cut(cap):
    net = nx.DiGraph()
    net.add_weighted_edges_from(edges, weight="capacity")
    net.add_weighted_edges_from(((0, i, cap[i-1]) for i in range(1, 1+nl)), weight="capacity")
    net.add_weighted_edges_from(((i, Gsize, cap[i-1]) for i in range(1+nl, Gsize)), weight="capacity")
    value, (src, snk) = nx.minimum_cut(net, 0, Gsize, capacity="capacity")
    keep = (0,) + tuple(i for i in range(1, Gsize)
                        if (i <= nl and i in src) or (i > nl and i in snk))
    assert sum(cap[i-1] for i in range(1, Gsize) if i not in keep) == value
    return value, keep

def optimize(F, witness=False):
    live = np.ones(len(U), dtype=bool)
    for i in F:
        live &= survives[i]
    mass = np.zeros(Gsize, dtype=np.int64)
    np.add.at(mass, group[live], W[U[live]])
    cover, keep = cut(tuple(mass[1:].tolist()))
    forced = sum(int(W[i]) for i in F)
    common = int(mass[0])
    left, right = int(mass[1:1+nl].sum()), int(mass[1+nl:].sum())
    score = forced + common + left + right - cover
    mix_bonus = min(left, right) - cover
    assert mix_bonus >= 0
    if not witness:
        return score, mix_bonus
    ids = sorted(list(F) + U[live & np.isin(group, keep)].tolist())
    assert len(set(ids)) == len(ids) and sum(int(W[i]) for i in ids) == score
    mi = mo = 62
    Y = X[ids]
    for j, x in enumerate(Y):
        ii, oo = minima(x, Y[:j+1])
        mi, mo = min(mi, int(ii.min())), min(mo, int(oo.min()))
    assert mi >= 12 and mo >= 12
    print("forced profiles:", [X[i].tolist() for i in F])
    print("forced/common/left/right/cover/score/score-minus-P/mix-bonus:",
          forced, common, left, right, cover, score, score-P, mix_bonus)
    print("retained orbit count, exact minimum intersection and omissions:", len(ids), mi, mo)
    if score > P:
        bits = np.zeros(len(X), dtype=np.uint8)
        bits[ids] = 1
        print("COUNTEREXAMPLE: lexicographic profile IDs, little-bit-order membership hex:",
              np.packbits(bits, bitorder="little").tobytes().hex())
    return score, mix_bonus

base = optimize(())
print("unforced union score and mix bonus:", base)
if base[0] > P:
    optimize((), True)

single = {(i,): optimize((i,)) for i in outs}
assert all(single[i,] == single[mirror[i],] for i in outs)
ranked = sorted(outs, key=lambda i: (-single[i,][0], i))
top = ranked[:32]
print("rank-32 score, total tied there, selected there:",
      single[top[-1],][0], sum(v[0] == single[top[-1],][0] for v in single.values()),
      sum(single[i,][0] == single[top[-1],][0] for i in top))
pairs = {tuple(sorted((i, j))): optimize((i, j)) for i, j in combinations(top, 2)
         if compatible(X[i], X[j])}
for F, val in pairs.items():
    reflected = tuple(sorted(mirror[i] for i in F))
    if reflected in pairs:
        assert pairs[reflected] == val

for name, data in (("singletons", single), ("top-32 compatible pairs", pairs)):
    print(name, "tested:", len(data))
    if not data:
        continue
    hist = Counter(val[0] for val in data.values())
    print("highest distinct scores (score, multiplicity):", sorted(hist.items(), reverse=True)[:5])
    print("wins, ties, strict improvements over better surviving endpoint, largest such improvement:",
          sum(n for s,n in hist.items() if s>P), hist[P],
          sum(bonus>0 for _,bonus in data.values()), max(bonus for _,bonus in data.values()))
    Fbest = min(data, key=lambda F: (-data[F][0], F))
    assert optimize(Fbest, True) == data[Fbest]
    h = hashlib.sha256()
    for F, (score, bonus) in sorted(data.items()):
        h.update(struct.pack("<iiqq", F[0], F[1] if len(F)>1 else -1, score, bonus))
    print("score table sha256 (<iiqq: id1,id2 or -1,score,mix bonus>):", h.hexdigest())
```
