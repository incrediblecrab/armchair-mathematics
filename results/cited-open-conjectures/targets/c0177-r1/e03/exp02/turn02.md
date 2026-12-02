```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

# Compare the observed port spectrum with the fragment in isolation.
# Then pin all eight vertices to detect constraints invisible on its four ports.
def edge(u, v):
    return min(u, v), max(u, v)

P = {edge(i, (i+1) % 5) for i in range(5)}
P |= {edge(5+i, 5+(i+2) % 5) for i in range(5)}
P |= {(i, i+5) for i in range(5)}
F = {e for e in P if set(e).isdisjoint((0, 5))}
H = nx.Graph(sorted(F))
fv = sorted(H)
ports = (1, 4, 7, 8)
r = (1, 1, 2, 3)
abc = "AB23"
def canon(t):
    return min(t, tuple(1-x if x < 2 else x for x in t))

d0 = dict(nx.all_pairs_shortest_path_length(H))
pairs = [(i, j, d0[u][v]) for (i,u), (j,v) in combinations(enumerate(fv), 2)]
bare = [t for t in product(range(4), repeat=8) if t == canon(t) and
        all(t[i] != t[j] or d > r[t[i]] for i,j,d in pairs)]
def project(t):
    return canon(tuple(t[fv.index(v)] for v in ports))
def text(t):
    return "".join(abc[c] for c in t)

bareports = {project(t) for t in bare}
print("isolated fragment: full colourings modulo low swap, port tuples:", len(bare), len(bareports))
print("isolated port spectrum:", sorted(map(text, bareports)), flush=True)

sym = [tuple(fv.index(m[v]) for v in fv)
       for m in nx.isomorphism.GraphMatcher(H, H).isomorphisms_iter()]
orders = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
def shifted(k):
    return {(k+u, k+v) for u,v in F}
def join(old, k, o):
    return tuple((old[i], k+p) for i,p in zip(o, ports))

inside = (P - {(0,5), (1,6)}) | shifted(10)
hist = Counter()
spectra = Counter()
universal = set(bare)
minimum = None
for o in orders:
    J = join((0,5,1,6), 10, o)
    for j in J:
        for e in sorted(inside):
            if not set(j).isdisjoint(e):
                continue
            for q in orders:
                K = join(j+e, 20, q)
                E = ((inside | set(J)) - {j,e}) | shifted(20) | set(K)
                G = nx.Graph(sorted(E))
                assert nx.is_connected(G) and len(G) == 26 and len(E) == 39
                vs = sorted(G)
                ds = dict(nx.all_pairs_shortest_path_length(G))
                X = {v: tuple(4*i+c+1 for c in range(4)) for i,v in enumerate(vs)}
                cnf = []
                for v in vs:
                    cnf.append(X[v])
                    cnf.extend((-a,-b) for a,b in combinations(X[v], 2))
                for u,v in combinations(vs, 2):
                    cnf.extend((-X[u][c], -X[v][c]) for c in range(4) if ds[u][v] <= r[c])
                good = set()
                with Minisat22(bootstrap_with=cnf) as s:
                    for t in bare:
                        if not s.solve(assumptions=[X[20+v][c] for v,c in zip(fv,t)]):
                            continue
                        pos = set(s.get_model())
                        colors = {v: [c for c in range(4) if X[v][c] in pos] for v in vs}
                        assert all(len(cs) == 1 for cs in colors.values())
                        w = {v: cs[0] for v,cs in colors.items()}
                        assert all(w[u] != w[v] or ds[u][v] > r[w[u]] for u,v in combinations(vs,2))
                        assert tuple(w[20+v] for v in fv) == t
                        good.add(t)
                assert len({project(t) for t in good}) == 33
                hist[len(good)] += 1
                spectra[frozenset(good)] += 1
                universal &= good
                if minimum is None or len(good) < minimum[0]:
                    minimum = (len(good), J, (j,e), K,
                               next((text(t) for t in bare if t not in good), None))

assert sum(hist.values()) == 684
universal_labelled = [t for t in universal if all(
    canon(tuple(t[i] for i in p)) in universal for p in sym)]
print("full-fragment extension count histogram:", sorted(hist.items()))
print("distinct full spectra on representatives:", len(spectra))
print("full-fragment colourings extending on every labelled wiring, modulo low swap:", len(universal_labelled))
if universal_labelled:
    print("one universally extendible fragment colouring in order", fv, ":", text(min(universal_labelled)))
print("minimum: count, first joins, second cuts, second joins, one excluded bare colouring:", minimum)
```
