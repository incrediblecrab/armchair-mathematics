```python
import itertools as it
import random, shutil, time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

print("available generators/compilers:",
      {x: shutil.which(x) for x in ("plantri", "plantri-full", "g++", "clang++")},
      flush=True)
start = time.monotonic()

def bipyramid(n):
    r = n - 2
    return sorted(tuple(sorted((h, i, (i+1) % r)))
                  for i in range(r) for h in (r, r+1))

def graph_of(F):
    G = nx.Graph()
    for f in F:
        G.add_edges_from(it.combinations(f, 2))
    return G

def split_parent(n, seed):
    rng = random.Random(seed)
    F = bipyramid(6)
    for v in range(6, n):
        E = sorted(graph_of(F).edges())
        a, b = rng.choice(E)
        old = [f for f in F if a in f and b in f]
        assert len(old) == 2
        F = [f for f in F if f not in old]
        for f in old:
            c, = set(f) - {a,b}
            F += [tuple(sorted((a,c,v))), tuple(sorted((b,c,v)))]
        F.sort()
    return F

def validate_parent(F):
    G = graph_of(F)
    n = len(G)
    assert nx.check_planarity(G)[0] and len(G.edges) == 3*n-6
    triangles = {tuple(sorted((a,b,c))) for a,b in G.edges
                 for c in set(G[a]) & set(G[b])}
    assert triangles == set(F) and len(F) == len(set(F)) == 2*n-4
    assert min(dict(G.degree()).values()) >= 4
    return G

def deletion_reps(G):
    todo = set(G)
    perms = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    reps = []
    while todo:
        d = min(todo)
        reps.append(d)
        todo -= {p[d] for p in perms}
    return reps

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def candidates(n, nb, fm, G):
    assert n < 31
    allv = (1 << n)-1
    u = np.arange(1 << n, dtype=np.uint32)
    touched = np.zeros_like(u)
    for f in fm:
        touched[(u & f) == 0] |= f
    u = u[(touched | u) == allv]
    path = np.zeros(len(u), dtype=bool)
    for v, N in enumerate(nb):
        z = u & N
        path |= ((u & (1 << v)) != 0) & ((z & (z - np.uint32(1))) != 0)
    u = u[path]
    raw = len(u)
    split = n//2
    def table(images):
        t = [0]
        for x in images:
            t += [a | (1 << x) for a in t]
        return np.array(t, dtype=np.uint32)
    for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        if all(v == p[v] for v in range(n)):
            continue
        lo = table([p[v] for v in range(split)])
        hi = table([p[v] for v in range(split,n)])
        image = lo[u & ((1 << split)-1)] | hi[u >> split]
        u = u[u <= image]
    return raw, u

def test_deletion(F, d):
    labels = sorted(set(it.chain.from_iterable(F)) - {d})
    ren = {x:i for i,x in enumerate(labels)}
    T = [tuple(ren[x] for x in f) for f in F if d not in f]
    G = graph_of(T)
    n = len(labels)
    assert set(G) == set(range(n))
    nb = [sum(1 << w for w in G[v]) for v in range(n)]
    fm = [sum(1 << w for w in f) for f in T]
    edges = sorted(tuple(sorted(e)) for e in G.edges)
    em = {e:i for i,e in enumerate(edges)}
    fe = [tuple(em[tuple(sorted(e))] for e in it.combinations(f,2)) for f in T]
    def x(v,k): return 4*v+k+1
    eg = [4*n+1+i for i in range(len(edges))]
    ng = [4*n+1+len(edges)+v for v in range(n)]
    pairs = list(it.combinations(range(4),2))
    s = Counter(cores=1)
    with Minisat22() as sat:
        for v in range(n):
            sat.add_clause([x(v,k) for k in range(4)])
            for a,b in pairs:
                sat.add_clause([-x(v,a), -x(v,b)])
        sat.add_clause([x(0,0)])
        for i,(a,b) in enumerate(edges):
            for k in range(4):
                sat.add_clause([-eg[i], -x(a,k), -x(b,k)])
        for v,N in enumerate(nb):
            assert N.bit_count() >= 3
            for pair in pairs:
                sat.add_clause([-ng[v]] + [x(w,k) for w in bits(N) for k in pair])

        def model():
            pos = {i for i in sat.get_model() if i > 0}
            return [next(k for k in range(4) if x(v,k) in pos) for v in range(n)]
        def bad_vertices(c):
            return sum(1 << v for v in range(n)
                       if len({c[w] for w in G[v]}) < min(3,len(G[v])))
        if sat.solve(assumptions=eg+ng):
            c = model()
            assert bad_vertices(c) == 0 and all(c[a] != c[b] for a,b in edges)
            s["proper_skip"] = 1
            return s
        raw, remaining = candidates(n, nb, fm, G)
        s.update(raw_U=raw, orbit_U=len(remaining))
        while len(remaining):
            u = int(remaining[0])
            marked = [j for j,f in enumerate(fm) if not (u & f)]
            guards = [ng[v] for v in bits(u)]
            if sat.solve(assumptions=eg+guards):
                s["proper_witness"] += 1
            else:
                required = sorted({i for j in marked for i in fe[j]})
                if not sat.solve(assumptions=[eg[i] for i in required]+guards):
                    print("REDUCED UNSAT: parent faces =", F, "delete =", d,
                          "U in parent labels =", [labels[v] for v in bits(u)], flush=True)
                    raise RuntimeError("Independent original-graph verification needed")
                s["nonproper_witness"] += 1
            c = model()
            # Check this witness on the actual stellated graph, using open neighborhoods.
            H = G.copy()
            cc = c.copy()
            for j in marked:
                facecolors = {c[v] for v in T[j]}
                assert len(facecolors) == 3
                cc.append(next(iter(set(range(4))-facecolors)))
                H.add_edges_from((len(cc)-1,v) for v in T[j])
            assert all(len({cc[w] for w in H[v]}) >= min(3,len(H[v])) for v in H)
            # The same witness covers exactly those U avoiding its deficient vertices
            # and meeting every non-rainbow bounded face.
            covers = (remaining & bad_vertices(c)) == 0
            for j,f in enumerate(T):
                if len({c[v] for v in f}) != 3:
                    covers &= (remaining & fm[j]) != 0
            assert covers[0]
            remaining = remaining[~covers]
    return s

cases = [(f"bipyramid-{n}", bipyramid(n)) for n in range(16,21)]
cases += [(f"split-{n}-seed-{seed}", split_parent(n,seed))
          for n,seed in [(16,245),(16,246),(17,245),(18,246)]]
total = Counter()
for name,F in cases:
    G = validate_parent(F)
    reps = deletion_reps(G)
    counts = Counter()
    for d in reps:
        counts.update(test_deletion(F,d))
    total.update(counts)
    print(name, "deletions", reps, dict(counts),
          "elapsed", round(time.monotonic()-start,1), flush=True)
    if time.monotonic()-start > 210:
        break
print("TOTAL", dict(total), flush=True)
```
