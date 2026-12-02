```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm, prod
from random import Random
from time import monotonic
import numpy as np

start = monotonic()
N = 2**12 * (2**8 + 2**4 + 1) * (2**6 - 1) * (2**2 - 1)
target = F(89, 325)
dtype = np.int16

# Fold the three outer simple roots of D4 by triality over GF(8).
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return c

M = [[mul(a, b) for b in range(8)] for a in range(8)]
inv = [0] + [M[a].index(1) for a in range(1, 8)]
A = ((0, 1), (5, 4))
B = ((1, 2), (6, 5))
C = ((2, 3), (7, 6))
D = ((2, 7), (3, 6))
roots = []
for transpose in (False, True):
    for spec in [[(B, 1)]] + [
        [(A, t), (C, M[t][t]), (D, M[M[t][t]][M[t][t]])]
        for t in (1, 2, 4)
    ]:
        roots.append([
            (j, i, t) if transpose else (i, j, t)
            for root, t in spec for i, j in root
        ])

def project(v, r):
    v = list(v)
    for i, j, t in r:
        v[i] ^= M[t][v[j]]
    s = inv[next(x for x in v if x)]
    return tuple(M[s][x] for x in v)

def orbit(seed, gens, act):
    states, index = [seed], {seed: 0}
    images = [[] for _ in gens]
    for v in states:
        for i, g in enumerate(gens):
            w = act(v, g)
            if w not in index:
                index[w] = len(states)
                states.append(w)
            images[i].append(index[w])
    return states, index, [np.array(x, dtype=dtype) for x in images]

e1, e2 = (1, 0) + (0,)*6, (0, 1) + (0,)*6
natural, ix, gl = orbit(e1, roots, project)
assert len(natural) == 2457
plane = tuple(sorted([ix[e2]] + [ix[(1,t) + (0,)*6] for t in range(8)]))
points, _, gp = orbit(plane, gl, lambda v,g: tuple(sorted(int(g[i]) for i in v)))
assert len(points) == 819

lines = [[] for _ in natural]
for i, plane in enumerate(points):
    for j in plane:
        lines[j].append(i)
assert all(len(L) == 3 for L in lines)
adj = [set() for _ in points]
for L in lines:
    for i,j in combinations(L, 2):
        adj[i].add(j)
        adj[j].add(i)
triangles = {(i,j,k) for i in range(819) for j in adj[i] if i < j
             for k in adj[i] & adj[j] if j < k}
assert triangles == set(map(tuple, lines))
assert all(len(s) == 18 for s in adj)
L = np.array(lines, dtype=dtype)
for p,g in zip(gp,gl):
    assert np.array_equal(np.sort(p[L], axis=1), L[g])
dist = np.full(819, -1, dtype=dtype)
dist[0] = 0
queue = [0]
for i in queue:
    for j in adj[i]:
        if dist[j] < 0:
            dist[j] = dist[i] + 1
            queue.append(j)
print("subdegrees", np.bincount(dist).tolist(), "triangles", len(triangles), flush=True)

def inverse(p):
    q = np.empty_like(p)
    q[p] = np.arange(len(p), dtype=dtype)
    return q

# Obtain transversals by sifting. The known group order certifies
# completeness: products of the collected transversals are distinct.
def chain(gens):
    n = len(gens[0])
    I = np.arange(n, dtype=dtype)
    T = [None]*n
    T[0] = I
    q = [0]
    for j in q:
        for g in gens:
            k = int(g[j])
            if T[k] is None:
                T[k] = g[T[j]]
                q.append(k)
    assert len(q) == n
    T = np.stack(T)
    U = np.stack([inverse(t) for t in T])
    rng = Random(n)
    walk = I
    levels = []
    while prod(len(t) for _,t,_ in levels) < N//n:
        for _ in range(5):
            walk = rng.choice(gens)[walk]
        h = U[walk[0]][walk]
        for b,t,u in levels:
            k = int(h[b])
            if k not in t:
                t[k], u[k] = h, inverse(h)
                break
            if k != b:
                h = u[k][h]
        else:
            moved = np.flatnonzero(h != I)
            if moved.size:
                b = int(moved[0])
                k = int(h[b])
                levels.append((b, {b:I, k:h}, {b:I, k:inverse(h)}))
    assert n * prod(len(t) for _,t,_ in levels) == N
    return I, T, U, [0]+[b for b,_,_ in levels], [list(t.values()) for _,t,_ in levels]

def batches(I, levels):
    S = I[None,:]
    j = len(levels)
    while j and len(levels[j-1])*len(S) <= 1024:
        j -= 1
        S = np.concatenate([g[S] for g in levels[j]])
    def rec(i, p):
        if i == j:
            yield p[S]
        else:
            for g in levels[i]:
                yield from rec(i+1, p[g])
    yield from rec(0,I)

refs = {d:int(np.flatnonzero(dist == d)[0]) for d in (1,2,3)}
subs = {d:{} for d in refs}
kernel = {d:[] for d in refs}
delta = []
for gens in (gp, gl):
    I,T,U,base,levels = chain(gens)
    n = len(I)
    hist = np.zeros(n+1, dtype=np.int64)
    for rows in batches(I, levels):
        fixed = np.count_nonzero(rows == I, axis=1)
        hist += np.bincount(fixed, minlength=n+1)
        if n == 819:
            for d,r in refs.items():
                col = rows[:,r]
                ks, ids = np.unique(col, return_index=True)
                for k,idx in zip(ks.tolist(), ids.tolist()):
                    if k not in subs[d]:
                        subs[d][k] = rows[idx].copy()
                if np.any(col == r):
                    kernel[d].append(rows[col == r])
    H = N//n
    assert hist[0] == 0 and sum(map(int,hist)) == H
    # In H each element h contributes 1/f(h); summing over all n
    # stabilizers counts every element with fixed objects exactly once.
    v = 1 - sum(F(int(hist[k]), int(k)*H) for k in np.flatnonzero(hist))
    delta.append(v)
    print("degree", n, "stabilizer", H, "fixed-count histogram",
          {int(k):int(hist[k]) for k in np.flatnonzero(hist)}, flush=True)
    print("exact delta", str(v), "derangements", int(N*v),
          "excess over target", str(v-target), flush=True)
    if n == 819:
        PT, PU, Pbase = T,U,base
        K = {d:np.ascontiguousarray(np.concatenate(kernel[d]).T) for d in refs}
        for d in refs:
            assert len(subs[d])*K[d].shape[1] == H
        del kernel

# Independently recover the zero-fixed classes. With x normalized to
# send 0 to a reference r, every conjugator to y sends (0,r) to
# (j,y(j)). Its remaining freedom is exactly the two-point stabilizer.
def normalize(x):
    ds = dist[PU[np.arange(819), x]]
    d = int(ds.max())
    a = int(np.flatnonzero(ds == d)[0])
    c = PT[a][subs[d][int(PU[a,x[a]])]]
    return d, inverse(c)[x[c]]

def transport(norm, y, first=False):
    d,z = norm
    A = K[d]
    total = 0
    dest = PU[np.arange(819), y]
    for j in np.flatnonzero(dist[dest] == d):
        t = PT[j][subs[d][int(dest[j])]]
        b = Pbase[1]
        ids = np.flatnonzero(t[A[z[b]]] == y[t[A[b]]])
        for b in Pbase[2:]:
            if not len(ids):
                break
            ids = ids[t[A[z[b],ids]] == y[t[A[b,ids]]]]
        if first and len(ids):
            return True
        total += len(ids)
    return total

def order(p):
    seen = bytearray(len(p))
    o = 1
    for i in range(len(p)):
        if not seen[i]:
            a,k = i,0
            while not seen[a]:
                seen[a] = 1
                k += 1
                a = int(p[a])
            o = lcm(o,k)
    return o

def power(p, e):
    h = np.arange(len(p),dtype=dtype)
    while e:
        if e & 1:
            h = p[h]
        p = p[p]
        e >>= 1
    return h

Ip = np.arange(819,dtype=dtype)
Il = np.arange(2457,dtype=dtype)
mass = [F(0), F(0)]
classes = {}
cert = []
def classify(x,y,o):
    fp,fl = int(np.count_nonzero(x==Ip)), int(np.count_nonzero(y==Il))
    if (fp or mass[0]==delta[0]) and (fl or mass[1]==delta[1]):
        return
    key = (o,fp,fl)
    reps = classes.setdefault(key,[])
    if any(transport(z,x,True) for z in reps):
        return
    z = normalize(x)
    c = transport(z,x)
    assert c and c % o == 0 and N % c == 0
    reps.append(z)
    cert.append((o,c,fp,fl))
    for k,f in enumerate((fp,fl)):
        if f == 0:
            mass[k] += F(1,c)
            assert mass[k] <= delta[k]

rng = Random(324819)
draws = 0
while mass != delta and monotonic()-start < 245:
    x,y = Ip,Il
    for _ in range(rng.randrange(18,54)):
        i = rng.randrange(len(gp))
        x,y = gp[i][x],gl[i][y]
    draws += 1
    if np.any(x==Ip) and np.any(y==Il):
        continue
    o = order(x)
    classify(x,y,o)
    for e in range(2,o):
        if o % e == 0:
            classify(power(x,e),power(y,e),o//e)
print("zero-fixed classes (order, centralizer, fixed points, fixed triangles):")
print(sorted(Counter(cert).items()))
print("class mass", list(map(str,mass)), "unaccounted mass",
      [str(v-s) for v,s in zip(delta,mass)], "draws", draws)
print("order-13 contributions",
      [str(sum(F(1,c) for o,c,p,l in cert if o==13 and (p,l)[k]==0)) for k in (0,1)])
```
