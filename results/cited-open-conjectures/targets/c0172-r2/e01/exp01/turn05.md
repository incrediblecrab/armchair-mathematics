```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Solver

# Independently check the minimum-trace word AAB on the whole graph,
# without transfer matrices, predetermined rim colors, or periodicity clauses.
@lru_cache(None)
def triang(i, j):
    if j <= i + 1:
        return ((),)
    return tuple(tuple(sorted(L + R + ((i, h, j),)))
                 for h in range(i + 1, j)
                 for L in triang(i, h) for R in triang(h, j))

tiles = {"A": (triang(0, 5)[1], 1), "B": (triang(0, 5)[5], 3)}
for name, (faces, mask) in tiles.items():
    print(name, "faces", faces, "stellate",
          [f for k, f in enumerate(faces) if mask >> k & 1])

def instance(word):
    n = len(word)
    assert n >= 3
    faces = []
    preceding = set()
    for i, t in enumerate(word):
        j = (i + 1) % n
        r, s = f"r{i}", f"r{j}"
        g = f"g{i}"
        faces.extend([("H", r, g), (r, s, g), (s, "H", g)])
        polygon = (r, s, f"J{j}", f"x{i}", f"y{i}", f"J{i}")
        fs, mask = tiles[t]
        local = []
        for h, f in enumerate(fs):
            a, b, c = (polygon[z] for z in f)
            if mask >> h & 1:
                u = f"p{i}:{h}"
                local.extend([(a, b, u), (b, c, u), (c, a, u)])
            else:
                local.append((a, b, c))
        faces.extend(local)
        if j == 0:
            preceding = {u for f in local if "J0" in f for u in f} - {"J0"}

    incidence = Counter(tuple(sorted(e)) for f in faces for e in combinations(f, 2))
    boundary = {tuple(sorted(e)) for i in range(n)
                for e in [(f"J{i}", f"y{i}"), (f"y{i}", f"x{i}"),
                          (f"x{i}", f"J{(i+1)%n}")]}
    assert {e for e, count in incidence.items() if count == 1} == boundary
    assert all(count in (1, 2) for count in incidence.values())
    vertices = sorted({v for e in incidence for v in e})
    assert len(vertices) - len(incidence) + len(faces) == 1
    N = {v: set() for v in vertices}
    for v, w in incidence:
        N[v].add(w)
        N[w].add(v)
    return vertices, N, preceding, len(incidence), len(faces)

def direct(word, verbose=False):
    vs, N, preceding, edges, face_count = instance(word)
    X = {(v,c): 4*i+c+1 for i,v in enumerate(vs) for c in range(4)}
    Y = [4*len(vs)+c+1 for c in range(4)]
    cnf = [[X["H",3]]]
    for v in vs:
        xs = [X[v,c] for c in range(4)]
        cnf.append(xs)
        cnf.extend([-a,-b] for a,b in combinations(xs,2))
        # A neighborhood fails exactly if all its colors fit in t-1 colors.
        t = min(len(N[v]),3)
        for avoid in combinations(range(4),t-1):
            cnf.append([X[w,c] for w in N[v] for c in range(4) if c not in avoid])
    for c in range(4):
        xs = [X[v,c] for v in sorted(preceding)]
        cnf.append([-Y[c]] + xs)
        cnf.extend([-x,Y[c]] for x in xs)
    returns = []
    coloring = None
    with Solver(name="g3",bootstrap_with=cnf) as solver:
        for a in range(4):
            for b in range(4):
                for s in range(16):
                    ass = [X["r0",a],X["J0",b]]
                    ass += [y if s>>c & 1 else -y for c,y in enumerate(Y)]
                    if solver.solve(assumptions=ass):
                        returns.append((a,b,s))
                        model = set(solver.get_model())
                        phi = {v:next(c for c in range(4) if X[v,c] in model) for v in vs}
                        assert all(len({phi[w] for w in N[v]}) >= min(len(N[v]),3)
                                   for v in vs)
                        assert s == sum(1<<c for c in {phi[w] for w in preceding})
                        if coloring is None:
                            coloring = phi
    print("AAB repetitions",len(word)//3,"V,E,bounded faces",(len(vs),edges,face_count),
          "whole-graph returning seam states",returns,flush=True)
    if verbose:
        print("preceding-sector neighbors of J0",sorted(preceding),
              "one coloring (0-based)",coloring,flush=True)

for k in (1,2,3,7):
    direct("AAB"*k,verbose=(k==1))
```
