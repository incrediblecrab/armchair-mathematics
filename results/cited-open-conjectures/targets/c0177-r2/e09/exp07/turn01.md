```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (1, 1, 2, 3)

def cnf(g):
    assert set(g) == set(range(len(g)))
    f = []
    for u in g:
        x = [4*u+c+1 for c in range(4)]
        f.append(x)
        f.extend([-a, -b] for a, b in combinations(x, 2))
        for v, d in nx.single_source_shortest_path_length(g, u, cutoff=3).items():
            if u < v:
                f.extend([-(4*u+c+1), -(4*v+c+1)] for c in range(4) if d <= R[c])
    return f

def decode(model, n):
    pos = set(x for x in model if x > 0)
    return tuple(next(c for c in range(4) if 4*u+c+1 in pos) for u in range(n))

def models(g):
    with Solver(name="g4", bootstrap_with=cnf(g)) as s:
        for m in s.enum_models():
            yield decode(m, len(g))

def checked_minima(g, col):
    ds = dict(nx.all_pairs_shortest_path_length(g))
    mins = tuple(min((ds[u][v] for u, v in combinations(range(len(g)), 2)
                      if col[u] == col[v] == c), default=float("inf")) for c in range(4))
    assert all(d > r for d, r in zip(mins, R))
    return mins

ch = [(0,2), (1,3), (4,6), (8,10), (11,13), (12,14)]
rim = nx.cycle_graph(16)
rim.add_edges_from(ch + [(5,9), (7,15)])
tri = [set(range(a,b+1)) for a,b in ch]
hist = Counter()
for col in models(rim):
    hist[sum(1 << j for j,t in enumerate(tri) if any(col[v] == 3 for v in t))] += 1
hit = {m for m in range(64) if all(m & b for b in hist)}
minimal = sorted(m for m in hit if all((m ^ (1 << j)) not in hit
                                        for j in range(6) if m & (1 << j)))
print("rim chord order", ch, "labelled colourings", sum(hist.values()),
      "B triangle masks:counts", sorted(hist.items()))
print("minimal hitting masks", minimal, "all hitting supports by size",
      sorted(Counter(m.bit_count() for m in hit).items()), flush=True)

pairs = [set(map(int,p)) for p in ("13","14","15","23","24","25","35","45")]
core = nx.Graph()
core.add_nodes_from(range(8))
core.add_edges_from((i,j) for i,j in combinations(range(8),2) if pairs[i].isdisjoint(pairs[j]))
base = nx.Graph()
for cycle in [(0,3,9,2,1,8), (4,7,12), (5,6,13)]:
    nx.add_cycle(base, cycle)
base.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13),
                     (1,20),(9,21),(3,16),(8,19)])
base.add_edges_from((14+i,14+j) for i,j in core.edges())
assert nx.is_connected(base) and len(base) == 22 and set(dict(base.degree()).values()) == {3}
core_states = set(models(core))
base_models = list(models(base))
print("standalone core states", len(core_states), "join base colourings", len(base_models),
      "surviving core states", len({c[14:] for c in base_models}), flush=True)

perms = list(permutations(range(3)))
identity = (0,1,2)
stats = Counter()
for p,q in product(perms, repeat=2):
    twist = {(7,12):(1,0,2), (6,13):(1,0,2), (1,20):(0,2,1), (3,16):p, (8,19):q}
    g = nx.Graph()
    for a,b in base.edges():
        u,v = sorted((a,b))
        g.add_edges_from((22*i+u, 22*j+v) for i,j in enumerate(twist.get((u,v),identity)))
    assert len(g) == 66 and nx.is_connected(g) and set(dict(g.degree()).values()) == {3}
    f = cnf(g)
    # Identifying variables across sheets is a separate diagnostic, never used in the full solve.
    projected = [[(1 if x > 0 else -1)*(1+(abs(x)-1)%88) for x in clause] for clause in f]
    with Solver(name="g4", bootstrap_with=projected) as s:
        constant = s.solve()
    with Solver(name="g4", bootstrap_with=f) as s:
        full = s.solve()
        if full:
            c = decode(s.get_model(),66)
            mins = checked_minima(g,c)
            assert all(c[22*i+14:22*i+22] in core_states for i in range(3))
            if (p,q) == ((2,1,0),(1,2,0)):
                print("join example p,q",p,q,"sheet-major witness",
                      ["".join(map(str,c[22*i:22*i+22])) for i in range(3)],"minima",mins)
        else:
            print("UNSAT candidate join p,q",p,q,flush=True)
    stats[constant,full] += 1
print("36 joins: (sheet-constant SAT, unrestricted SAT):count", dict(stats))
```
