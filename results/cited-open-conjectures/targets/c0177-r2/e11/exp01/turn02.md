```python
from itertools import combinations, product, chain
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
deadline = start + 245
n, N = 18, 26
pair = lambda i, j: (min(i, j), max(i, j))
cp = list(combinations(range(n), 2))
vp = list(combinations(range(N), 2))
radii = (1, 1, 2, 3)
names = ("13", "14", "15", "23", "24", "25", "35", "45")
qe = [(i, j) for i, j in combinations(range(8), 2) if set(names[i]).isdisjoint(names[j])]
seams = [(0, 20), (1, 23), (2, 24), (3, 25)]
fixed = [(18+i, 18+j) for i, j in qe] + seams
qd = dict(nx.all_pairs_shortest_path_length(nx.Graph(qe)))
states = [w for w in product(range(4), repeat=8)
          if all(w[i] != w[j] or qd[i][j] > radii[w[i]]
                 for i, j in combinations(range(8), 2))]
swap = lambda w: tuple(1-c if c < 2 else c for c in w)
reps = [w for w in states if w < swap(w)]
assert (len(states), len(reps)) == (108, 54)

# Place a diamond on each possible edge of the sharp 14-vertex cap.
old = {(0,10), (2,10), (10,11), (4,11), (5,11), (6,7), (12,13)}
for cycle in [(0,3,9,2,1,8), (4,7,12), (5,6,13)]:
    old.update(pair(cycle[i-1], x) for i, x in enumerate(cycle))
order = [3,8,1,9] + [v for v in range(14) if v not in (3,8,1,9)]
C = {pair(order.index(i), order.index(j)) for i, j in old}
assert len(C) == 19
seeds = []
for i, j in sorted(C):
    seeds.append(frozenset((C-{(i,j)}) |
                           {(i,14), (j,17), (14,15), (14,16), (15,16), (15,17), (16,17)}))

# Independent count of the labelled radius-two search domain: deleting two
# edges and preserving all degrees is precisely a two-edge switch.
def connected(es):
    adj = [[] for _ in range(n)]
    for i, j in es:
        adj[i].append(j)
        adj[j].append(i)
    seen, todo = {0}, [0]
    while todo:
        for j in adj[todo.pop()]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == n

near = set(seeds)
for seed in seeds:
    for (a,b), (c,d) in combinations(seed, 2):
        if len({a,b,c,d}) != 4:
            continue
        base = seed - {(a,b), (c,d)}
        for e, f in [(pair(a,c),pair(b,d)), (pair(a,d),pair(b,c))]:
            if e not in base and f not in base:
                g = base | {e,f}
                if connected(g):
                    near.add(g)
print("labelled connected caps within two edge deletions of a seed:", len(near), flush=True)

pool = IDPool(start_from=2)
cnf = [[1]]
memo = {}
def OR(xs):
    k = set(xs)
    if 1 in k:
        return 1
    k.discard(-1)
    if not k:
        return -1
    if len(k) == 1:
        return next(iter(k))
    k = tuple(sorted(k))
    if k not in memo:
        z = pool.id()
        memo[k] = z
        cnf.append([-z, *k])
        cnf.extend([z, -x] for x in k)
    return memo[k]
def AND(x,y):
    return -OR((-x,-y))

E = [[1 if i == j else -1 for j in range(N)] for i in range(N)]
for i,j in cp:
    E[i][j] = E[j][i] = pool.id()
for i,j in fixed:
    E[i][j] = E[j][i] = 1
for i in range(n):
    cnf.extend(CardEnc.equals([E[i][j] for j in range(n) if i != j],
                              bound=2 if i<4 else 3, vpool=pool,
                              encoding=EncType.seqcounter).clauses)
D = {1:E}
for r in (2,3):
    d = [[1]*N for _ in range(N)]
    for i,j in vp:
        d[i][j] = d[j][i] = OR(chain([D[r-1][i][j]],
            (AND(E[j][k],D[r-1][k][i]) for k in range(N) if k not in (i,j))))
    D[r] = d
# No path of length <=3 between distinct cap vertices can go through Q.
assert all(pair(i-18,j-18) not in qe for (_,i),(_,j) in combinations(seams,2))
reach = D[3][0][:n]
for _ in range(5):
    reach = [OR(AND(reach[t], D[3][t][j]) for t in range(n)) for j in range(n)]
cnf.extend([lit] for lit in reach)
synth = Solver(name="m22", bootstrap_with=cnf)
del cnf, memo

# Bound the number of missing edges of at least one seed; never impose the
# bound on the final unrestricted synthesis call.
bounds = (2,3,4,5)
top = pool.top
signals = {k: [] for k in bounds}
for seed in seeds:
    with ITotalizer(lits=[-E[i][j] for i,j in sorted(seed)], ubound=max(bounds),
                    top_id=top) as tot:
        top = tot.top_id
        synth.append_formula(tot.cnf.clauses)
        for k in bounds:
            signals[k].append(-tot.rhs[k])
guards = {}
for k in bounds:
    top += 1
    guards[k] = top
    synth.add_clause([-top, *signals[k]])

cv = lambda i,c: 1+4*i+c
oh = []
for i in range(N):
    oh.append([cv(i,c) for c in range(4)])
    oh.extend([-cv(i,c),-cv(i,b)] for c,b in combinations(range(4),2))
pins = [[cv(n+i,c) for i,c in enumerate(w)] for w in reps]

def certificate(g):
    dist = dict(nx.all_pairs_shortest_path_length(g))
    def compat(r):
        h = nx.empty_graph(N)
        h.add_edges_from((i,j) for i,j in vp if dist[i][j] > r)
        return h
    ca, cb = compat(2), compat(3)
    cycles, masks = [], []
    nb = cases = 0
    for B in chain([()], nx.enumerate_all_cliques(cb)):
        nb += 1
        left = set(g)-set(B)
        for A in nx.find_cliques(ca.subgraph(left)) if left else [()]:
            cases += 1
            deleted = sum(1<<v for v in chain(A,B))
            if any(not (m&deleted) for m in masks):
                continue
            c = next((c for c in nx.cycle_basis(g.subgraph(left-set(A))) if len(c)%2), None)
            assert c is not None, (A,B)
            assert all(g.has_edge(c[i-1],v) for i,v in enumerate(c))
            cycles.append(c)
            masks.append(sum(1<<v for v in c))
    print("NEGATIVE: eligible B, maximal-A cases, odd cycles (use first disjoint):",
          nb, cases, cycles, flush=True)

best = 109
clauses_added = tested = 0
phase = "diamond seeds"
hist = Counter()
def score(edges, model=None):
    global best, clauses_added, tested
    g = nx.empty_graph(N)
    g.add_edges_from(edges)
    g.add_edges_from(fixed)
    assert nx.is_connected(g.subgraph(range(n))) and all(d==3 for _,d in g.degree())
    dist = dict(nx.all_pairs_shortest_path_length(g, cutoff=3))
    close = {(i,j):dist[i].get(j,4) for i,j in vp}
    if model is not None:
        assert all((D[r][i][j] in model)==(d<=r)
                   for (i,j),d in close.items() for r in (1,2,3))
    conflicts = [[-cv(i,c),-cv(j,c)] for (i,j),d in close.items()
                 for c,r in enumerate(radii) if d<=r]
    cuts, surviving = set(), []
    with Solver(name="m22", bootstrap_with=oh+conflicts) as colour:
        for s, p in zip(reps,pins):
            if colour.solve(assumptions=p):
                m = set(colour.get_model())
                w = tuple(next(c for c in range(4) if cv(i,c) in m) for i in range(N))
                assert w[n:] == s
                assert all(w[i]!=w[j] or d>radii[w[i]] for (i,j),d in close.items())
                if not surviving:
                    witness = w
                surviving.extend((s,swap(s)))
                cut = {D[radii[w[i]]][i][j] for i,j in vp if w[i]==w[j]} - {-1}
                assert 1 not in cut
                cuts.add(tuple(sorted(cut)))
    h = len(surviving)
    tested += 1
    hist[h] += 1
    if not h:
        print("CANDIDATE CAP EDGES", sorted(edges), "SEAMS", seams, flush=True)
        certificate(g)
        return False
    if h < best:
        best = h
        print("new minimum", h, "phase", phase, "cap", sorted(edges), "seams", seams,
              "witness", "".join(map(str,witness)), "core mask lex low bit first",
              hex(sum(1<<states.index(s) for s in surviving)), flush=True)
    for cut in sorted(cuts):
        synth.add_clause(cut)
    clauses_added += len(cuts)
    return True

ok = all(score(s) for s in seeds)
print("seed survivor histogram:", sorted(hist.items()), flush=True)
for k in (*bounds, None):
    if not ok or monotonic() >= deadline:
        break
    phase = "unrestricted" if k is None else f"at most {k} missing seed edges"
    count0 = tested
    status = "time budget; inconclusive"
    while monotonic() < deadline:
        synth.conf_budget(300)
        ans = synth.solve_limited(assumptions=[] if k is None else [guards[k]])
        if ans is None:
            continue
        if not ans:
            status = "UNSAT: this domain is excluded"
            break
        m = set(synth.get_model())
        es = frozenset((i,j) for i,j in cp if E[i][j] in m)
        if k is not None:
            assert min(len(s-es) for s in seeds) <= k
        if k == 2:
            assert es in near
        ok = score(es,m)
        if not ok:
            status = "certified counterexample"
            break
    print(phase, status, "additional fully scored caps", tested-count0,
          "elapsed", round(monotonic()-start,1), flush=True)
print("fully scored", tested, "witness clauses", clauses_added,
      "histogram", sorted(hist.items()), flush=True)
synth.delete()
```
