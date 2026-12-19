```python
import numpy as np
from itertools import combinations
from collections import Counter

# Window g means g(e_j) = sign(g[j]) e_|g[j]|, with positions numbered from 1.
# s_1,...,s_5 swap adjacent positions; s_6 swaps and negates positions 5,6.
G = [tuple(range(1, 7))]
index = {G[0]: 0}
length, parent, last, right = [0], [-1], [-1], []
for v, g in enumerate(G):
    row = []
    for j in range(6):
        h = list(g)
        a = min(j, 4)
        sign = -1 if j == 5 else 1
        h[a], h[a+1] = sign*h[a+1], sign*h[a]
        h = tuple(h)
        if h not in index:
            index[h] = len(G)
            G.append(h)
            length.append(length[v] + 1)
            parent.append(v)
            last.append(j)
        row.append(index[h])
    right.append(row)

n = len(G)
ids = np.arange(n, dtype=np.int32)
L = np.array(length, dtype=np.int16)
R = np.array(right, dtype=np.int32)
RT = R.T.copy()
desc = ((L[R] < L[:, None]) * (1 << np.arange(6))).sum(axis=1)
drop = np.where(L[R] < L[:, None], R, ids[:, None]).T.copy()
assert n == 23040 and L.max() == 30

# Left reflection (a,b,c) in the root e_a - c e_b.
labels = [(a, b, c) for a, b in combinations(range(1, 7), 2) for c in (1, -1)]
simple = np.array([(b == a+1 and c == 1) or (a,b,c) == (5,6,-1)
                   for a,b,c in labels])
N = np.empty((n, 30), dtype=np.int32)
for t, (a, b, c) in enumerate(labels):
    f = list(range(7)) + list(range(-6, 0))
    f[a], f[b], f[-a], f[-b] = c*b, c*a, -c*b, -c*a
    N[:, t] = [index[(f[h], f[j], f[k], f[p], f[q], f[r])]
               for h,j,k,p,q,r in G]
assert np.all((L[N] < L[:, None]).sum(axis=1) == L)

def project(nodes):
    p = ids.copy()
    for ell in range(29, -1, -1):
        layer = ids[L == ell]
        for j in nodes:
            y = R[layer, j]
            up = L[y] > ell
            p[layer[up]] = p[y[up]]
    return p

def greedy_below(v, starts):
    # Bruhat lifting: peel a last letter of v and drop it from
    # each start exactly when it is a right descent of that start.
    u = starts
    while v:
        u = drop[last[v], u]
        v = parent[v]
    return u == 0

def full_interval(v):
    # Independent forward subword computation over all 23,040 elements.
    word = []
    while v:
        word.append(last[v])
        v = parent[v]
    inside = np.zeros(n, dtype=bool)
    inside[0] = True
    for j in reversed(word):
        inside |= inside[RT[j]]
    return inside

def certificate(w, x, z, p):
    I = full_interval(w)
    def degree(u):
        return int(I[N[u]].sum())
    assert p[w] == w and p[x] == x and I[z] and full_interval(z)[x]
    assert degree(x) == L[w] and degree(z) > L[w]
    E = [t for t, y in enumerate(N[x]) if I[y] and L[y] > L[x] and p[y] == y]
    print("w,x,z =", G[w], G[x], G[z])
    print("lengths(w,x,z) =", tuple(int(L[u]) for u in (w,x,z)),
          "degrees(w,x,z) =", tuple(degree(u) for u in (w,x,z)))
    print("all eligible upward (left label, window, length gap, degree) =",
          [(labels[t], G[y], int(L[y]-L[x]), degree(y)) for t in E for y in [N[x,t]]])
    print("positive unrestricted upward left labels =",
          [labels[t] for t,y in enumerate(N[x]) if I[y] and L[y]>L[x] and degree(y)>L[w]])

branch = project([0,1,2,4,5])
old = R[int(L.argmax()), 3]
fields = ("tops", "comparable", "zero", "zero_with_witness", "zero_with_positive_up",
          "positive_up_but_no_positive_eligible_cover", "counterexamples",
          "unique_eligible_detector", "witness_but_no_simple_detector")

for i, m in [(2,1440), (3,960)]:
    K = [j for j in range(6) if j+1 not in (i,4)]
    p = project(K)
    M = ids[p == ids]
    assert len(M) == m
    rank = np.full(n, -1, dtype=np.int32)
    rank[M] = np.arange(m)
    P = rank[p[N[M]]]
    eligible = N[M] == p[N[M]]
    gap = L[N[M]] - L[M, None]
    order = np.array([greedy_below(v, M) for v in M])  # row upper, column lower
    tops = [k for k,w in enumerate(M) if desc[w] == sum(1 << j for j in K)]
    tops.sort(key=lambda k: branch[M[k]] != old)
    print("\ni =", i, "quotient size =", m, "exact-descent tops =", len(tops),
          "priority tops =", sum(branch[M[k]] == old for k in tops))
    counts = np.zeros(len(fields), dtype=np.int64)
    hist = Counter()
    best = None
    for k in tops:
        w = M[k]
        inside = order[k]
        I = full_interval(w)
        assert np.array_equal(I, inside[rank[p]])
        degree = inside[P].sum(axis=1)
        assert np.array_equal(degree, I[N[M]].sum(axis=1))
        assert degree[k] == L[w] and np.all(degree[inside] >= L[w])
        zero = inside & (degree == L[w])
        pos = inside & (degree > L[w])
        # Every ambient witness z projects to a positive maximum p(z) >= z:
        # I is coset-stable, and left reflection commutes with right multiplication.
        decisive = zero & order[pos].any(axis=0)
        hits = (gap > 0) & pos[P]
        det = hits & eligible
        nh = hits.sum(axis=1)
        nd = det.sum(axis=1)
        cover = (det & (gap == 1)).any(axis=1)
        simp = det[:,simple].any(axis=1)
        assert not np.any(zero & (nh > 0) & ~decisive)
        stats = [1, inside.sum(), zero.sum(), decisive.sum(), (zero & (nh>0)).sum(),
                 (zero & (nh>0) & ~cover).sum(), (decisive & (nd==0)).sum(),
                 (decisive & (nd==1)).sum(), (decisive & ~simp).sum()]
        counts += stats
        hist.update(map(int, nd[decisive]))
        if branch[w] == old:
            print("priority", G[w], dict(zip(fields, map(int, stats))))
        for j in np.flatnonzero(decisive):
            key = (nd[j] == 0, not cover[j], not simp[j], -int(nd[j]), int(nh[j]-nd[j]))
            if best is None or key > best[0]:
                x = M[j]
                hidden = np.flatnonzero(hits[j] & ~eligible[j])
                z = N[x,hidden[0]] if hidden.size else M[np.flatnonzero(pos & order[:,j])[0]]
                best = (key, w, x, z)
    print("totals", dict(zip(fields, map(int, counts))))
    print("eligible detector count -> decisive pairs", dict(sorted(hist.items())))
    if best is not None:
        print("counterexample" if best[0][0] else "closest miss")
        certificate(*best[1:], p)
```
