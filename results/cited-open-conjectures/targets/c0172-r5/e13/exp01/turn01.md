```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22

rim = (0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5, 11, 12)
outer = (0, 12, 11, 5, 15, 16)
V = tuple(range(19))

@lru_cache(None)
def triangulations(p):
    if len(p) == 2:
        return ((),)
    return tuple(((p[0], p[i], p[-1]),) + l + r
                 for i in range(1, len(p)-1)
                 for l in triangulations(p[:i+1])
                 for r in triangulations(p[i:]))

def gaps(H):
    ix = [i for i, v in enumerate(rim) if v in H]
    rr = rim + rim
    return [rr[i:j+1] for i, j in zip(ix, ix[1:] + [ix[0]+13])]

def wings(H, fans_only=False):
    ps = gaps(H)
    hub_faces = tuple((13, p[0], p[-1]) for p in ps)
    if fans_only:
        yield hub_faces + tuple((p[0], p[i], p[i+1])
                                for p in ps for i in range(1, len(p)-1))
    else:
        for pieces in product(*(triangulations(p) for p in ps)):
            yield hub_faces + sum(pieces, ())

A, = wings(set(rim) - {1, 4, 9, 12})
center = ((18, 4, 10), (18, 10, 9), (18, 9, 14), (18, 14, 4))

def edges(f):
    return {tuple(sorted(e)) for e in combinations(f, 2)}

def cores():
    # Keep all four B triangles used by the logged obstruction available,
    # but do not require any of them to be marked.
    fixed = ((8, 9, 10), (8, 10, 13), (5, 11, 13),
             (11, 12, 13), (12, 0, 13))
    for l, r in product(triangulations((13, 0, 1, 2, 3, 4, 10)),
                        triangulations((13, 8, 7, 6, 5))):
        B = fixed + l + r
        if any((0, 2) in edges(f) for f in B):
            continue  # would duplicate A's off-seam chord
        if sum(13 in f for f in B) < 12:
            yield "keep-four", B
    # Exhaust every triangulation of the four gaps with these exact spokes.
    for B in wings({1, 10, 7, 11}):
        yield "degree-four", B
    for B in wings({1, 10, 6}, fans_only=True):
        yield "degree-three", B

def canon(fs):
    return tuple(sorted(tuple(sorted(f)) for f in fs))

def geometry(B):
    F = canon(A + tuple(tuple(v if v < 10 else v+4 for v in f) for f in B)
              + center)
    assert len(set(F)) == len(F) == 30
    mult = Counter(e for f in F for e in edges(f))
    out_edges = {tuple(sorted(e)) for e in zip(outer, outer[1:] + outer[:1])}
    assert len(mult) == 48 and set(mult.values()) == {1, 2}
    assert {e for e in mult if mult[e] == 1} == out_edges
    N = [set() for _ in V]
    for u, v in mult:
        N[u].add(v)
        N[v].add(u)
    # Check every link, not just Euler characteristic and edge multiplicities.
    for v in V:
        link = defaultdict(set)
        for f in F:
            if v in f:
                a, b = [u for u in f if u != v]
                link[a].add(b)
                link[b].add(a)
        assert set(link) == N[v]
        assert sorted(map(len, link.values())) == (
            [1, 1] + [2]*(len(link)-2) if v in outer else [2]*len(link))
        reached = {next(iter(link))}
        while True:
            new = reached.union(*(link[u] for u in reached))
            if new == reached:
                break
            reached = new
        assert reached == N[v]
    return F, N

def tipped(F, S):
    fs = []
    for i, f in enumerate(F):
        if i not in S:
            fs.append(f)
            continue
        t = 19 + sorted(S).index(i)
        fs.extend((a, b, t) for a, b in combinations(f, 2))
    E = sorted({e for f in fs for e in edges(f)})
    N = [set() for _ in range(19+len(S))]
    for a, b in E:
        N[a].add(b)
        N[b].add(a)
    return fs, E, N

def search(F, N):
    nf = len(F)
    inc = [{i for i, f in enumerate(F) if v in f} for v in V]
    x = lambda v, c: 1 + 4*v + c
    r = tuple(range(77, 77+nf))
    g = tuple(range(77+nf, 77+nf+19))
    colors = set(range(4))
    cnf = []
    for v in V:
        cnf.append([x(v, c) for c in range(4)])
        cnf.extend([-x(v, a), -x(v, b)] for a, b in combinations(range(4), 2))
        for T in combinations(range(4), min(3, len(N[v]))-1):
            cnf.append([-g[v]] + [x(u, c) for u in sorted(N[v])
                                  for c in sorted(colors-set(T))])
    for i, f in enumerate(F):
        cnf.extend([-r[i], -x(u, c), -x(v, c)]
                   for u, v in combinations(f, 2) for c in range(4))

    def features(col):
        R = {i for i, f in enumerate(F) if len({col[u] for u in f}) == 3}
        D = {v for v in V if len({col[u] for u in N[v]}) < min(3, len(N[v]))}
        return R, D

    records = []
    with Minisat22(bootstrap_with=cnf) as w, Minisat22() as m:
        # m-variable nf+1+v means v is on NO marked face.
        for v in V:
            h = nf+1+v
            for i in sorted(inc[v]):
                m.add_clause([-h, -(i+1)])
            m.add_clause([h] + [i+1 for i in sorted(inc[v])])

        def model(guard):
            if not w.solve(assumptions=sorted(guard)):
                return None
            pos = {k for k in w.get_model() if k > 0}
            return tuple(next(c for c in range(4) if x(v, c) in pos) for v in V)

        while m.solve():
            pos = {k for k in m.get_model() if k > 0}
            S = {i for i in range(nf) if i+1 in pos}
            must = {r[i] for i in S} | {g[v] for v in V if not inc[v] & S}
            col = model(set(r+g)) if not records else None
            if col is None:
                col = model(must | set(g))
            if col is None:
                col = model(must | set(r))
            if col is None:
                col = model(must)
            if col is None:
                return records, S

            # Grow the class without ever requiring properness or a fixed trace.
            def flags(col):
                R, D = features(col)
                return {r[i] for i in R} | {g[v] for v in V if v not in D}

            keep = flags(col)
            assert must <= keep
            for a in r+g:
                if a not in keep:
                    candidate = model(keep | {a})
                    if candidate is not None:
                        col = candidate
                        nxt = flags(col)
                        assert keep | {a} <= nxt
                        keep = nxt
            R, D = features(col)
            assert S <= R and all(inc[v] & S for v in D)

            # Independently validate the witness on the actual tipped graph.
            ext = col + tuple(next(iter(colors-{col[u] for u in F[i]}))
                              for i in sorted(S))
            _, _, NN = tipped(F, S)
            assert all(len({ext[u] for u in ns}) >= min(len(ns), 3) for ns in NN)
            records.append(("".join(map(str, col)), tuple(sorted(S)),
                            tuple(sorted(set(range(nf))-R)), tuple(sorted(D))))
            m.add_clause([i+1 for i in range(nf) if i not in R] +
                         [nf+1+v for v in sorted(D)])
    return records, None

jobs = list(cores())
assert Counter(kind for kind, _ in jobs) == {
    "keep-four": 139, "degree-four": 40, "degree-three": 1}
assert len({canon(B) for _, B in jobs}) == len(jobs) == 180
stats = defaultdict(Counter)
hist = Counter()
worst = {}
start = monotonic()
for j, (kind, B) in enumerate(jobs, 1):
    F, N = geometry(B)
    rec, hit = search(F, N)
    if hit is not None:
        fs, E, _ = tipped(F, hit)
        print("CANDIDATE pending independent count", j, kind, "B", canon(B),
              "marked", [F[i] for i in sorted(hit)], "edges", E,
              "bounded", fs, "outer", outer, flush=True)
        break
    d = len(N[17])
    k = len(rec)
    s = stats[kind, d]
    s["cores"] += 1
    s["single"] += k == 1
    s["witnesses"] += k
    s["cores_using_repair"] += any(row[3] for row in rec)
    hist[k] += 1
    if kind not in worst or k > worst[kind][0]:
        worst[kind] = (k, j, canon(B), rec)
    if j % 30 == 0:
        print("completed", j, "seconds", round(monotonic()-start, 2), flush=True)
else:
    for key in sorted(stats):
        print(key, dict(stats[key]))
    print("COVER-SIZE HISTOGRAM", sorted(hist.items()))
    print("ALL PASS", len(jobs), "all bounded-face markings", len(jobs)*2**30,
          "with center faces kept bare", len(jobs)*2**26)
    for kind, (k, j, B, rec) in worst.items():
        print("MAX", kind, k, "job", j, "local B", B,
              "rows=(core colors,selected face indices,nonrainbow indices,deficient vertices)",
              rec if k <= 12 else rec[:3])
```
