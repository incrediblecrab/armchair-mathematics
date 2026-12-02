```python
import time
from collections import Counter, defaultdict
from math import factorial, prod
import numpy as np

start = time.monotonic()
E = tuple(range(1, 9))

def simples(kind):
    return [(i, i+1, 1) for i in range(7)] + (
        [(7, 7, -1)] if kind == "B8" else [(6, 7, -1)])

def right(v, r):
    i, j, f = r
    a = list(v)
    a[i], a[j] = f*v[j], f*v[i]
    return tuple(a)

def reflections(S):
    T = list(S)
    recipe = [None]*8
    for k, (i, j, f) in enumerate(T):
        for m, s in enumerate(S):
            p = right(E, s)
            a, b = p[i], p[j]
            c, d = sorted((abs(a)-1, abs(b)-1))
            r = (c, d, f if a*b > 0 else -f)
            if r not in T:
                T.append(r)
                recipe.append((m, k))  # r = s T[k] s
    return T, recipe

def weight(kind, K):
    v = [0]*8
    if kind == "B8":
        v[7] = int(7 in K)
        last = 6
    else:
        v[6] = int(6 in K) + int(7 in K)
        v[7] = int(7 in K) - int(6 in K)
        last = 5
    for i in range(last, -1, -1):
        v[i] = v[i+1] + int(i in K)
    return tuple(v)

def orbit_size(kind, v):
    m = Counter(map(abs, v))
    signs = 8-m[0] if m[0] or kind == "B8" else 7
    return (factorial(8)//prod(factorial(c) for c in m.values())) << signs

def pack(v):
    return sum((8+int(a)) << (5*i) for i, a in enumerate(v))

def field(v, i):
    return (v >> (5*i)) & 31

def reflect(v, r):
    i, j, f = r
    a = field(v, i)
    if i == j:
        return v ^ ((a ^ (16-a)) << (5*i))
    b = field(v, j)
    c, d = (b, a) if f == 1 else (16-b, 16-a)
    return v ^ ((a ^ c) << (5*i)) ^ ((b ^ d) << (5*j))

def act_weight(u, v):
    a = [0]*8
    for i, j in enumerate(u):
        a[abs(j)-1] = v[i] if j > 0 else -v[i]
    return tuple(a)

def maximal_window(hinv):
    # w0=-Id in both groups. The dual of minimal h is maximal x=-h.
    ans = [0]*8
    for i in range(8):
        j = ((int(hinv) >> (5*i)) & 31)-8
        ans[abs(j)-1] = -(i+1) if j > 0 else i+1
    return tuple(ans)

def quotient(v, S, T, recipe):
    # h*v identifies h W_R. Along a simple ascent the new minimal
    # representative is s*h, whose inverse window is h^{-1}*s.
    V = np.array([pack(v)], dtype=np.uint64)
    H = np.array([pack(E)], dtype=np.uint64)
    vs, hs, layers = [], [], []
    n = 0
    while True:
        vs.append(V)
        hs.append(H)
        layers.append((n, n+len(V)))
        n += len(V)
        nv, nh = [], []
        for r in S:
            i, j, f = r
            a, b = field(V, i), field(V, j)
            asc = a > b if f == 1 else a+b > 16
            if asc.any():
                nv.append(reflect(V[asc], r))
                nh.append(reflect(H[asc], r))
        if not nv:
            break
        V, take = np.unique(np.concatenate(nv), return_index=True)
        H = np.concatenate(nh)[take]
    V, H = np.concatenate(vs), np.concatenate(hs)
    order = np.argsort(V).astype(np.int32)
    sortedV = V[order]
    assert np.all(sortedV[1:] > sortedV[:-1])
    A = np.empty((len(T), n), dtype=np.int32)
    for k, r in enumerate(T):
        if k < 8:
            rv = reflect(V, r)
            loc = np.searchsorted(sortedV, rv)
            assert np.array_equal(sortedV[loc], rv)
            A[k] = order[loc]
        else:
            s, j = recipe[k]
            A[k] = A[s][A[j][A[s]]]
    rank = np.empty(n, dtype=np.uint8)
    for k, (lo, hi) in enumerate(layers):
        rank[lo:hi] = k
    return H, order, sortedV, A, rank, layers

def upward_closure(seed, A, layers):
    # Work in the dual quotient. Projected reflection edges are comparable
    # and include every quotient cover. Carry a seed ID to certify reachability.
    result = seed.copy()
    for lo, hi in layers[1:]:
        nb = A[:, lo:hi]
        if result.dtype == np.bool_:
            result[lo:hi] |= np.any((nb < lo) & result[nb], axis=0)
        else:
            v = np.max(np.where(nb < lo, result[nb], 0), axis=0)
            np.maximum(result[lo:hi], v, out=result[lo:hi])
    return result

jobs = []
for kind in ("B8", "D8"):
    S = simples(kind)
    dist, front = {E: 0}, [E]
    for k in range(1, 5):
        nxt = []
        for u in front:
            for s in S:
                g = right(u, s)
                if g not in dist:
                    dist[g] = k
                    nxt.append(g)
        front = nxt
    groups = defaultdict(list)
    for u, k in dist.items():
        K = tuple(i for i, s in enumerate(S) if dist.get(right(u, s), 5) < k)
        groups[K].append((u, k))
    print(kind, "tops by codimension", sorted(Counter(dist.values()).items()),
          "distinct full descent filters", len(groups), flush=True)
    for K, tops in groups.items():
        v = weight(kind, K)
        jobs.append((orbit_size(kind, v), kind, K, tops))
jobs.sort(key=lambda j: j[:3])

stats = defaultdict(Counter)
hist = defaultdict(Counter)
best = {}
failures = 0

def scan(job):
    global failures
    N, kind, K, tops = job
    S = simples(kind)
    T, recipe = reflections(S)
    nt = len(T)
    assert nt == (64 if kind == "B8" else 56)
    v = weight(kind, K)
    H, order, sv, A, rank, layers = quotient(v, S, T, recipe)
    assert len(H) == N
    ids = np.arange(N, dtype=np.int32)
    R = tuple(i+1 for i in range(8) if i not in K)
    for u, codim in tops:
        w = tuple(-j for j in u)
        L = nt-codim
        key = pack(act_weight(u, v))
        loc = np.searchsorted(sv, np.uint64(key))
        assert int(sv[loc]) == key
        p = int(order[loc])
        assert rank[p] == codim and maximal_window(H[p]) == w

        # x=-h <= w=-u iff u <= h. Membership of t*x in I_w
        # depends only on the quotient point of t*h, with no minimality test.
        inside = upward_closure(ids == p, A, layers)
        d = inside[A].sum(axis=0, dtype=np.uint8)
        assert d[p] == L and np.all(d[inside] >= L)
        zero = inside & (d == L)
        pos = inside & (d > L)
        c = stats[kind, codim]
        c.update(tops=1, pairs=int(inside.sum()), zero=int(zero.sum()))
        if not pos.any():
            continue
        wit = upward_closure(np.where(pos, ids+1, 0), A, layers)
        h = np.flatnonzero(zero & (wit != 0))
        c["eligible"] += len(h)
        if not len(h):
            continue
        nb = A[:, h]
        up = rank[nb] < rank[h]
        raw = up & pos[nb]
        simple = raw[:8].sum(axis=0)
        minimal = np.stack([reflect(H[h], t) == H[nb[k]] for k, t in enumerate(T)])
        assert np.all(~raw[:8] | minimal[:8])
        kept = raw & minimal
        nr, nk = raw.sum(axis=0), kept.sum(axis=0)
        c.update(no_simple=int((simple == 0).sum()), lone=int((nk == 1).sum()),
                 lone_nonsimple=int(((nk == 1) & (simple == 0)).sum()),
                 filtered=int((nr > nk).sum()), failed=int((nk == 0).sum()),
                 raw_edges=int(nr.sum()), maximal_edges=int(nk.sum()))
        hist[kind].update(zip(map(int, simple), map(int, nk)))
        for j, a in enumerate(h):
            score = (int(simple[j] == 0), int(nk[j] == 1), int(nr[j]-nk[j]))
            if nk[j] and kind in best and score <= best[kind][0]:
                continue
            b = int(wit[a])-1
            def entry(g):
                return (maximal_window(H[g]), nt-int(rank[g]), int(d[g]))
            cert = dict(type=kind, R=R, w=w, length_w=L, x=entry(a), z=entry(b),
                        raw_positive=int(nr[j]), simple_positive=int(simple[j]),
                        maximal_positive=int(nk[j]))
            show = (up[:, j] & inside[nb[:, j]] & minimal[:, j]
                    if nk[j] == 0 else kept[:, j])
            cert["neighbors_(i,j,sign),window,length,degree"] = [
                ((T[k][0]+1, T[k][1]+1, T[k][2]), *entry(nb[k, j]))
                for k in np.flatnonzero(show)]
            if nk[j] == 0:
                failures += 1
                print("COUNTEREXAMPLE, ALL UPWARD MAXIMAL NEIGHBORS", cert, flush=True)
            else:
                best[kind] = score, cert

done = 0
for j, job in enumerate(jobs):
    if time.monotonic()-start > 255:
        break
    scan(job)
    done += 1
    if done % 30 == 0:
        print("progress", done, "/", len(jobs), "orbit size", job[0],
              "seconds", round(time.monotonic()-start, 1), flush=True)

print("completed groups", done, "/", len(jobs), "next job index", done)
for key, c in sorted(stats.items()):
    print(key, dict(c))
for kind in ("B8", "D8"):
    print(kind, "histogram (simple detectors, all maximal detectors):count",
          sorted(hist[kind].items()))
    if kind in best:
        print(kind, "illustrative survivor; x,z entries are (window,length,degree)",
              best[kind][1])
print("failures", failures, "seconds", round(time.monotonic()-start, 1))
```
