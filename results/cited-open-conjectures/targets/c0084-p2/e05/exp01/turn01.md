```python
from itertools import permutations, combinations
from collections import Counter
import ctypes.util
import importlib.util
import numpy as np

L = 28
E = (1, 2, 3, 4)
pairs = list(combinations(range(4), 2))
perms = list(permutations(E))
pid = {p: i for i, p in enumerate(perms)}

def simple(u, s):
    if s == 0:
        return (u[3]-4, u[1], u[2], u[0]+4)
    v = list(u)
    v[s-1], v[s] = v[s], v[s-1]
    return tuple(v)

def reflect(u, a, b, k):
    v = list(u)
    v[a], v[b] = u[b]+4*k, u[a]-4*k
    return tuple(v)

def maximal(u, J):
    return all(u[j-1] > u[j] for j in J)

dist = {E: 0}
front = [E]
for h in range(1, L+1):
    nxt = []
    for u in front:
        for s in range(4):
            v = simple(u, s)
            if v not in dist:
                dist[v] = h
                nxt.append(v)
    front = nxt

def subwords(w):
    word = []
    while w != E:
        s = next(s for s in range(4) if dist.get(simple(w, s), L+1) < dist[w])
        word.append(s)
        w = simple(w, s)
    I = {E}
    for s in reversed(word):
        I |= {simple(u, s) for u in I}
    return I, tuple(reversed(word))

def reflection_related(u, v):
    diff = [a for a in range(4) if u[a] != v[a]]
    if len(diff) != 2:
        return False
    a, b = diff
    return (v[a]-u[b]) % 4 == 0 and v[a]+v[b] == u[a]+u[b]

def certificate(w, x, z, J):
    I, word = subwords(w)
    assert x in I and z in I and x in subwords(z)[0]
    def degree(u):
        return sum(reflection_related(u, v) for v in I)
    eligible = sorted((v, degree(v)) for v in I if maximal(v, J)
                      and dist[v] > dist[x] and reflection_related(x, v))
    return dict(w=w, x=x, z=z, J=J, word=word, length=dist[w],
                size=len(I), dx=degree(x), dz=degree(z), eligible=eligible)

def bits(arr):
    return int.from_bytes(np.packbits(arr, bitorder='little').tobytes(), 'little')

masks = np.array([[(m >> a) & 1 for a in range(4)] for m in range(16)], dtype=np.int16)
sizes = masks.sum(axis=1)
cuts = [(i, r) for i in E for r in E]
offset = np.array([[[int(a+1 <= i)-int(p[a] < r) for a in range(4)]
                    for i, r in cuts] for p in perms], dtype=np.int16)
# C[p,A,i,r] is the constant in sum_{a in A} B_a for residues p.
C = (offset @ masks.T).transpose(0, 2, 1)
swaps = {}
for a, b in pairs:
    swaps[a,b] = np.array([pid[reflect(p, a, b, 0)] for p in perms])
other_subsets = {}
for a, b in pairs:
    c, d = (i for i in range(4) if i not in (a, b))
    other_subsets[a,b] = np.array([0, 1 << c, 1 << d, (1 << c) | (1 << d)])

def search(J):
    ws = [w for w in dist if maximal(w, J)]
    n = len(ws)
    ix = {w: i for i, w in enumerate(ws)}
    lens = np.array([dist[w] for w in ws])
    W = np.array(ws, dtype=np.int16)
    residues = 1 + (W-1) % 4
    pids = np.array([pid[tuple(p)] for p in residues])
    V = (W-residues)//4
    VS = V @ masks.T
    B = np.sort(V[:,None,:]+offset[pids], axis=2)[:,:,::-1]
    H = np.zeros((n, 5, 16), dtype=np.int16)
    H[:,1:,:] = np.cumsum(B, axis=2).transpose(0,2,1)

    # upper[i] represents all z in this finite domain with x_i <= z.
    upper = [(1 << n)-1] * n
    for col in H[:,1:4,:].reshape(n, -1).T:
        tab = {int(v): bits(col >= v) for v in np.unique(col)}
        upper = [u & tab[int(v)] for u, v in zip(upper, col)]

    adj, short, simple_left = [], [], []
    mins, maxs = W.min(axis=0).tolist(), W.max(axis=0).tolist()
    for x in ws:
        edges = covers = simples = 0
        for a, b in pairs:
            # This bound only discards windows outside the entire length ball.
            lo = -((x[b]-mins[a])//4)
            hi = (maxs[a]-x[b])//4
            for k in range(lo, hi+1):
                y = reflect(x, a, b, k)
                j = ix.get(y)
                if j is not None and dist[y] > dist[x]:
                    edges |= 1 << j
                    if dist[y] == dist[x]+1:
                        covers |= 1 << j
                    if abs(x[b]+4*k-x[a]) == 1:
                        simples |= 1 << j
        adj.append(edges)
        short.append(covers)
        simple_left.append(simples)

    stats = Counter()
    early = Counter()
    rare = None
    for wi, w in enumerate(ws):
        # Fixed-top Presburger bounds: for residue p, v(A) <= cap[p,A].
        cap = (H[wi,sizes,:][None,:,:] - C).min(axis=2)
        inside = np.flatnonzero(np.all(VS <= cap[pids], axis=1))
        v, sub, p = V[inside], VS[inside], pids[inside]
        deg = np.zeros(len(inside), dtype=np.int16)
        for a, b in pairs:
            post = swaps[a,b][p,None]
            cs = other_subsets[a,b]
            lim_a = (cap[post, cs | (1 << a)]-sub[:,cs]).min(axis=1)
            lim_b = (cap[post, cs | (1 << b)]-sub[:,cs]).min(axis=1)
            # Reflected height at a is v_b+k; at b it is v_a-k.
            lo, hi = v[:,a]-lim_b, lim_a-v[:,b]
            deg += np.maximum(0, hi-lo+1)
        h = dist[w]
        assert np.all(deg >= h) and deg[np.searchsorted(inside, wi)] == h
        positive = np.zeros(n, dtype=bool)
        positive[inside[deg > h]] = True
        P = bits(positive)
        zero = inside[deg == h].tolist()
        s = Counter(tops=1, comparable=len(inside), zero=len(zero))
        for i in zero:
            above = upper[i] & P
            if not above:
                continue
            s['zero_with_positive_above'] += 1
            targets = adj[i] & P
            if not targets:
                j = (above & -above).bit_length()-1
                cert = certificate(w, ws[i], ws[j], J)
                print("CANDIDATE", cert, flush=True)
                assert cert['dx'] == h < cert['dz']
                assert all(d == h for _, d in cert['eligible'])
                return True
            if targets.bit_count() == 1:
                s['exactly_one'] += 1
            if not (simple_left[i] & targets):
                s['no_simple_left_witness'] += 1
                if rare is None and h > 16:
                    j = (targets & -targets).bit_length()-1
                    rare = (w, ws[i], ws[j])
            if not (short[i] & targets):
                s['no_cover_witness'] += 1
        stats.update(s)
        if h <= 16:
            early.update(s)
    print("J", J, "through 16", dict(early), "through", L, dict(stats),
          "counterexamples", 0, flush=True)
    if rare is not None:
        print("Nonsimple rescue, independent subwords:", certificate(*rare, J), flush=True)
    return False

print("ball", L, len(dist), "Presburger backends",
      {s: bool(importlib.util.find_spec(s)) for s in ('z3','islpy','pysmt')},
      {s: ctypes.util.find_library(s) for s in ('z3','isl')}, flush=True)
if not search((1,3)):
    search((1,2))
```
