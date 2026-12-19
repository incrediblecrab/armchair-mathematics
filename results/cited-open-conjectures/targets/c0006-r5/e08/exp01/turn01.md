```python
from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache
import base64, json, zlib
import networkx as nx
import numpy as np

# Recover the templates rather than assuming that the 200 graphs share a quotient.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def quotient(g):
    rows = list(dict.fromkeys(g))
    reps = [g.index(r) for r in rows]
    h = nx.Graph()
    h.add_nodes_from((i, {"w": g.count(r)}) for i, r in enumerate(rows))
    h.add_edges_from((i, j) for i, j in combinations(range(len(rows)), 2)
                     if rows[i] >> reps[j] & 1)
    return h

def signature(h):
    lab = [(h.nodes[i]["w"], h.degree(i)) for i in h]
    return tuple(sorted((lab[i], tuple(sorted(lab[j] for j in h[i]))) for i in h))

def extend(g):
    n = len(g)
    full = (1 << n) - 1
    twinpred = [(i, g.index(r)) for i, r in enumerate(g) if g.index(r) != i]
    for d in range(1, full + 1):
        if any((d >> i & 1) and not (d >> j & 1) for i, j in twinpred):
            continue
        if any(not (g[i] & d) for i in bits(full ^ d)):
            continue
        a = tuple(((r & ~d) | (1 << n)) if d >> i & 1 else r
                  for i, r in enumerate(g)) + (d,)
        if all((a[i] >> j & 1) or (a[i] & a[j])
               for i, j in combinations(range(n), 2)):
            yield a

layers = [(0,)]
templates = []
for n in range(2, 12):
    buckets = defaultdict(list)
    layer = []
    for g in layers:
        for a in extend(g):
            h = quotient(a)
            bucket = buckets[signature(h)]
            if any(nx.is_isomorphic(h, q, node_match=lambda x,y: x["w"] == y["w"])
                   for q in bucket):
                continue
            bucket.append(h)
            layer.append(a)
    layers = layer
    free = sorted(a for a in layer if len(set(a)) == n)
    templates.extend(free)
    print("order, maximal triangle-free, twin-free:", n, len(layer), len(free), flush=True)

@lru_cache(None)
def compositions(s, n):
    if n == 0:
        return np.empty((int(s == 0), 0), dtype=np.int16)
    if n > s:
        return np.empty((0, n), dtype=np.int16)
    return np.array([np.diff((0,) + c + (s,)) for c in combinations(range(1,s), n-1)],
                    dtype=np.int16)

def weights(g):
    n = len(g)
    h = nx.Graph()
    h.add_nodes_from(range(n))
    h.add_edges_from((i,j) for i,j in combinations(range(n),2) if g[i] >> j & 1)
    autos = [tuple(f[i] for i in range(n))
             for f in nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter()]
    ind = list(nx.find_cliques(nx.complement(h)))
    if any(len(s) > 12 for s in ind):
        return []
    M = nx.to_numpy_array(h, nodelist=range(n), dtype=np.int16)
    I = np.array([[int(i in s) for s in ind] for i in range(n)], dtype=np.int16)
    seen_anchors, seen_weights, representatives = set(), set(), []
    for u,v in product(range(n), repeat=2):
        if not M[u,v] or (u,v) in seen_anchors:
            continue
        seen_anchors.update((p[u],p[v]) for p in autos)
        A, B = list(bits(g[u])), list(bits(g[v]))
        C = sorted(set(range(n)) - set(A) - set(B))
        assert not set(A).intersection(B)
        for dv in (11,12):
            # Some oriented edge has degrees (12,11) or (12,12):
            # max degree <= 12, and mean endpoint degree sum >= 4*171/30.
            P,Q,T = compositions(12,len(A)), compositions(dv,len(B)), compositions(18-dv,len(C))
            if not (len(P) and len(Q) and len(T)):
                continue
            ab = P @ M[np.ix_(A,B)] @ Q.T
            ac = P @ M[np.ix_(A,C)]
            bc = Q @ M[np.ix_(B,C)]
            cc = M[np.ix_(C,C)]
            pi, qi = P @ I[A], Q @ I[B]
            for t in T:
                e = ab + (ac @ t)[:,None] + (bc @ t)[None,:] + (t @ cc @ t)//2
                ix,jx = np.nonzero(e == 171)
                if not len(ix):
                    continue
                ok = np.all(pi[ix] + qi[jx] + t @ I[C] <= 12, axis=1)
                for i,j in zip(ix[ok],jx[ok]):
                    w = [0]*n
                    for group,counts in ((A,P[i]), (B,Q[j]), (C,t)):
                        for k,c in zip(group,counts):
                            w[k] = int(c)
                    if tuple(w) in seen_weights:
                        continue
                    orbit = {tuple(w[k] for k in p) for p in autos}
                    seen_weights.update(orbit)
                    r = min(orbit)
                    assert sum(r) == 30 and sum(r[i]*r[j] for i,j in h.edges) == 171
                    assert max(sum(r[i] for i in s) for s in ind) <= 12
                    representatives.append(r)
    return sorted(representatives)

data = []
for g in templates:
    w = weights(g)
    if w:
        data.append((g,w))
        print("quotient adjacency masks, weight-orbit count:", g, len(w), flush=True)
payload = base64.b85encode(zlib.compress(json.dumps(data,separators=(",",":")).encode(),9)).decode()
print("total minimum-edge weight orbits:",sum(len(w) for g,w in data))
print("replay payload:",payload if len(payload) < 24000 else ("length",len(payload)))
```
