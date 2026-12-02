```python
from itertools import product
from collections import Counter
import os, pickle, tempfile, time
import numpy as np

def geometry(q, n):
    def norm(v):
        a = next((x for x in v if x), 1)
        return tuple(x * pow(a, -1, q) % q for x in v)

    pts = [tuple((a // q**i) % q for i in range(n)) for a in range(1, q**n)]
    pts = [v for v in pts if v == norm(v)]
    ix = {v: i for i, v in enumerate(pts)}
    p = len(pts)
    gens = []
    if n >= 2:
        for op in (lambda v: v[1:] + v[:1],
                   lambda v: (v[1], v[0]) + v[2:],
                   lambda v: ((v[0]+v[1]) % q,) + v[1:],
                   lambda v: ((-v[0]) % q,) + v[1:]):
            g = bytes(ix[norm(op(v))] for v in pts)
            gens.append(bytes.maketrans(bytes(range(p)), g))
    el = [bytes(range(p))]
    ids = {el[0]: 0}
    for g in el:
        for h in gens:
            z = g.translate(h)
            if z not in ids:
                ids[z] = len(el)
                el.append(z)
    P = np.frombuffer(b''.join(el), np.uint8).reshape(len(el), p)
    inverse = np.array([ids[row.tobytes()] for row in np.argsort(P, axis=1).astype(np.uint8)])
    k = p // 2

    def lut(i, j):
        L = np.zeros((len(el), 1 << (j-i)), np.uint16)
        for t in range(i, j):
            z = 1 << (t-i)
            L[:, z:2*z] = L[:, :z] | (np.uint16(1) << P[:, t:t+1].astype(np.uint16))
        return L

    L, R = lut(0, k), lut(k, p)
    def image(g, mask):
        return L[g, mask & ((1 << k)-1)] | R[g, mask >> k]

    size = 1 << p
    full = size - 1
    frep = np.full(size, -1, np.int32)
    transport = np.zeros(size, np.int32)
    thinrep = {}
    orbits = []
    for f in range(size):
        if frep[f] >= 0:
            continue
        a = image(slice(None), f)
        orb, gi = np.unique(a, return_index=True)
        frep[orb] = f
        transport[orb] = inverse[gi]
        stab = np.flatnonzero(a == f)
        tr = np.full(size, -1, np.int32)
        thinrep[f] = tr
        comp = full ^ f
        t = 0
        while True:
            if tr[t] < 0:
                tr[image(stab, t)] = t
                orbits.append((f, t))
            if t == comp:
                break
            t = (t-comp) & comp

    def canon(f, t):
        a = int(frep[f])
        b = int(thinrep[a][image(transport[f], t)])
        assert b >= 0
        return a, b

    subs = []
    for u in range(n+1):
        m = (q**u-1)//(q-1)
        us, gi = np.unique(image(slice(None), (1 << m)-1), return_index=True)
        for U, g in zip(us, gi):
            emb = list(map(int, P[g, :m]))
            comp = np.zeros(size, np.uint16)
            for i, pos in enumerate(emb):
                comp.reshape(-1, 2, 1 << pos)[:, 1, :] |= np.uint16(1 << i)
            subs.append((u, int(U), comp))
    rank = np.full(size, n, np.int8)
    for u, U, _ in reversed(subs):
        v = U
        while True:
            rank[v] = u
            if not v:
                break
            v = (v-1) & U
    return dict(p=p, group=len(el), canon=canon, subs=subs, rank=rank,
                orbits=[(f,t) for f,t in orbits if rank[f|t] == n])

def prepare(q, n):
    gs = [geometry(q, u) for u in range(n+1)]
    types = [(u, f, t) for u, g in enumerate(gs) for f, t in g['orbits']]
    ix = {s:i for i,s in enumerate(types)}
    edges = []
    for number, (v, f, t) in enumerate(types):
        hist = Counter()
        for u, U, compress in gs[v]['subs']:
            ff, tt = int(compress[f]), int(compress[t])
            gu = gs[u]
            if gu['rank'][ff|tt] != u:
                continue
            for b, B, _ in gu['subs']:
                th = tt & B
                if gu['rank'][ff|th] == u:
                    a, c = gu['canon'](ff, th)
                    hist[ix[(u,a,c)], u-b] += 1
        assert hist[number,0] == 1
        edges.append([(a,s,m) for (a,s),m in hist.items()])
    mixed = [i for i,(u,f,t) in enumerate(types) if u == n and f and t]
    print('q,n,group,mixed orbits,states,compressed edges:',
          q,n,gs[-1]['group'],len(mixed),len(types),sum(map(len, edges)),flush=True)
    return types, edges, mixed

with tempfile.TemporaryDirectory() if False else tempfile.NamedTemporaryFile(
        prefix='mixed-fiber-types-', suffix='.pickle', delete=False) as out:
    data = {}
    for q,n in [(3,3),(2,4)]:
        data[q] = prepare(q,n)
    pickle.dump(data, out, protocol=5)
    print('Subtype table for the exact inversion:', out.name, flush=True)
```
