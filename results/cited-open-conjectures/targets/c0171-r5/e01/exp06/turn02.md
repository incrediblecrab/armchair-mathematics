```python
from itertools import product
from collections import Counter
from math import isqrt
import numpy as np
import networkx as nx
import sympy as sp

# All multiplicities 0,1,2; absent paths have length recorded as zero.
links = [(s, b, l) for s in (1, 2, 3) for b in (0, 1, 2)
         for l in ((0,) if b == 0 else (max(2, s), max(2, s)+1))]
arms = [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)]
def canonical(t):
    return min(u[k:]+u[:k] for u in (t, t[::-1]) for k in range(4))
reps = np.array([t for t in product(range(len(links)), repeat=4)
                 if t == canonical(t)])
LA = np.array(links)
AA = np.array(list(product(arms, repeat=4)))
scale = 10**10
weight = np.array([0] + [isqrt(scale**2//k) for k in range(1, 65)])
def shift(x):
    return np.roll(x, -1, axis=-1)

def radius(z, D, rad):
    s, b, l, a, h = z.transpose(2, 0, 1)
    longest = np.maximum(s, l)
    for i in range(4):
        j = (i+1) % 4
        for kind, t in enumerate((s[:, i], l[:, i], h[:, i])):
            for x in range(1, int(t.max()) + (kind == 2)):
                ok = x <= t if kind == 2 else x < t
                if not ok.any():
                    continue
                H = x + D[:, i, :]
                if kind != 2:
                    H = np.minimum(H, (t-x)[:, None]+D[:, j, :])
                pair = H + shift(H)
                twice = pair + longest
                leaves = H + h
                if kind == 2:
                    leaves[:, i] = np.where(a[:, i] == 1, t-x, leaves[:, i])
                else:
                    other = (np.where(b[:, i] > 0, pair[:, i]+l[:, i], -1)
                             if kind == 0 else
                             pair[:, i]+np.where(b[:, i] > 1, l[:, i], s[:, i]))
                    twice[:, i] = np.maximum(other, np.maximum(x+H[:, i], t-x+H[:, j]))
                ecc = np.maximum(twice.max(axis=1)//2, leaves.max(axis=1))
                np.minimum(rad, ecc, out=rad, where=ok)
    return rad

def edge_hist(z):
    s, b, l, a, h = z.T
    d = 2+b+np.roll(b, 1)+a
    c = Counter()
    def add(t, u, v, k):
        if not k:
            return
        if t == 1:
            c[int(u*v)] += int(k)
        else:
            c[4] += int(k*(t-2))
            c[int(2*u)] += int(k)
            c[int(2*v)] += int(k)
    for i in range(4):
        j = (i+1)%4
        add(s[i], d[i], d[j], 1)
        add(l[i], d[i], d[j], b[i])
        add(h[i], d[i], 1, a[i])
    return tuple(sorted((k, v) for k, v in c.items() if v))

def expanded(z):
    G = nx.Graph()
    p = 4
    for i, (s, b, l, a, h) in enumerate(z):
        for t in [s]+[l]*b:
            nx.add_path(G, [i, *range(p, p+t-1), (i+1)%4])
            p += t-1
        for _ in range(a):
            nx.add_path(G, [i, *range(p, p+h+0)])
            p += h
    return G

names = ['bare', 'bypass only', 'arms only', 'both']
ub = [2*scale]*4
finalists = [{} for _ in names]
covered = Counter()
refined = Counter()
for start in range(0, len(reps), 12):
    batch = LA[reps[start:start+12]]
    z = np.concatenate((np.repeat(batch, len(AA), axis=0),
                        np.tile(AA, (len(batch), 1, 1))), axis=2)
    s, b, l, a, h = z.transpose(2, 0, 1)
    d = 2 + b + np.roll(b, 1, axis=1) + a
    e = shift(d)
    Rlo = (np.where(s == 1, weight[d*e],
                    (s-2)*(scale//2)+weight[2*d]+weight[2*e])
           + b*((l-2)*(scale//2)+weight[2*d]+weight[2*e])
           + a*np.where(h == 1, weight[d],
                        (h-2)*(scale//2)+weight[2*d]+weight[2])).sum(axis=1)
    M = (s+b*l+a*h).sum(axis=1)
    cls = (b.max(axis=1)>0).astype(int) + 2*(a.max(axis=1)>0)
    pos = s.cumsum(axis=1)-s
    diff = np.abs(pos[:, :, None]-pos[:, None, :])
    D = np.minimum(diff, s.sum(axis=1)[:, None, None]-diff)
    hubs = np.maximum((D+shift(D)+np.maximum(s,l)[:,None,:]).max(axis=2)//2,
                      (D+h[:,None,:]).max(axis=2)).min(axis=1)
    # A hub is an admissible center. Prune only when its radius bound
    # already gives a certified margin greater than the current cutoff.
    keep = Rlo-scale*hubs <= np.asarray(ub)[cls]
    covered.update(dict(enumerate(np.bincount(cls, minlength=4))))
    if not keep.any():
        continue
    z, cls, Rlo, M = z[keep], cls[keep], Rlo[keep], M[keep]
    refined.update(dict(enumerate(np.bincount(cls, minlength=4))))
    rad = radius(z, D[keep], hubs[keep])
    lo = Rlo-scale*rad
    # Each edge weight is rounded downward with error less than 1/scale.
    hi = lo+M
    for g in np.unique(cls):
        rows = np.flatnonzero(cls == g)
        ub[g] = min(ub[g], int(hi[rows].min()))
        pool = finalists[g]
        for k in [k for k, v in pool.items() if v[0] > ub[g]]:
            del pool[k]
        for row in rows[lo[rows] <= ub[g]]:
            hist = edge_hist(z[row])
            key = (int(rad[row]), hist)
            pool.setdefault(key, (int(lo[row]), z[row].tolist()))

print("Labeled tuples covered:", (len(links)*len(arms))**4,
      "link orbit representatives:", len(reps))
for g, name in enumerate(names):
    pool = finalists[g]
    def margin(key):
        r, hist = key
        return sum(c/sp.sqrt(k) for k, c in hist)-r
    key = min(pool, key=margin)
    r, hist = key
    z = pool[key][1]
    G = expanded(z)
    ecc = Counter(nx.eccentricity(G).values())
    assert min(ecc) == r
    assert Counter(G.degree[u]*G.degree[v] for u,v in G.edges()) == dict(hist)
    print(name, "searched/refined:", covered[g], refined[g],
          "exact minimum R-rad:", margin(key),
          "rows (s,b,L,a,h):", z, "ecc:", dict(ecc),
          "degree-product histogram:", hist, flush=True)
```
