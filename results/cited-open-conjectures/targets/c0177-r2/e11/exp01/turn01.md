```python
from itertools import combinations, product, chain
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
deadline = start + 245
n, N = 18, 26
radii = (1, 1, 2, 3)
qnames = ("13", "14", "15", "23", "24", "25", "35", "45")
qedges = [(i, j) for i, j in combinations(range(8), 2)
          if set(qnames[i]).isdisjoint(qnames[j])]
ports = [qnames.index(x) for x in ("15", "25", "35", "45")]
fixed = [(n+i, n+j) for i, j in qedges] + [(i, n+j) for i, j in enumerate(ports)]
Q = nx.Graph(qedges)
qd = dict(nx.all_pairs_shortest_path_length(Q))
qpairs = list(combinations(range(8), 2))
states = [s for s in product(range(4), repeat=8)
          if all(s[i] != s[j] or qd[i][j] > radii[s[i]] for i, j in qpairs)]
assert len(states) == 108

def swap(s):
    return tuple((1-x if x < 2 else x) for x in s)

reps = [s for s in states if s < swap(s)]
assert len(reps) == 54

pool = IDPool(start_from=2)
clauses = [[1]]
memo = {}

def OR(xs):
    k = set(xs)
    if 1 in k:
        return 1
    k.discard(-1)
    if not k:
        return -1
    if len(k) == 1:
        return k.pop()
    k = tuple(sorted(k))
    if k not in memo:
        z = pool.id()
        memo[k] = z
        clauses.append([-z, *k])
        clauses.extend([z, -x] for x in k)
    return memo[k]

def AND(x, y):
    return -OR((-x, -y))

pairs = list(combinations(range(N), 2))
cap_pairs = list(combinations(range(n), 2))
E = [[1 if i == j else -1 for j in range(N)] for i in range(N)]
for i, j in cap_pairs:
    E[i][j] = E[j][i] = pool.id()
for i, j in fixed:
    E[i][j] = E[j][i] = 1
for i in range(n):
    vs = [E[i][j] for j in range(n) if i != j]
    clauses.extend(CardEnc.equals(vs, bound=2 if i < 4 else 3,
                                   vpool=pool, encoding=EncType.seqcounter).clauses)

# Keep a lexicographically largest cap adjacency string in every orbit.
def lex_ge_under(p):
    seq, seen = [], set()
    for i, j in cap_pairs:
        x, y = E[i][j], E[p[i]][p[j]]
        key = (min(x, y), max(x, y))
        if x != y and key not in seen:
            seq.append((x, y))
            seen.add(key)
    prefix = 1
    for t, (x, y) in enumerate(seq):
        clauses.append([-prefix, x, -y])
        if t+1 < len(seq):
            z = pool.id()
            clauses.extend(([-prefix, x, z], [-prefix, -y, z]))
            prefix = z

for i, j in combinations(range(4, n), 2):
    p = list(range(n))
    p[i], p[j] = j, i
    lex_ge_under(p)
for a, b, f in product(range(2), repeat=3):
    p = [2*f+a, 2*f+1-a, 2*(1-f)+b, 2*(1-f)+1-b] + list(range(4, n))
    lex_ge_under(p)

# Exact intact-join distance predicates: extend a shorter walk by one edge.
D = {1: E}
for r in (2, 3):
    old = D[r-1]
    d = [[1]*N for _ in range(N)]
    for i, j in pairs:
        d[i][j] = d[j][i] = OR(chain(
            [old[i][j]],
            (AND(E[j][k], old[k][i]) for k in range(N) if k != i and k != j)))
    D[r] = d

# A cap-to-cap path through Q needs >=4 edges: its distinct Q mates
# are nonadjacent. Hence D[3] restricted to the cap is its own third power.
assert all(not Q.has_edge(i, j) for i, j in combinations(ports, 2))
reach = D[3][0][:n]
for _ in range(5):
    reach = [OR(AND(reach[k], D[3][k][j]) for k in range(n)) for j in range(n)]
clauses.extend([lit] for lit in reach)

def cv(i, c):
    return 1 + 4*i + c

onehot = []
for i in range(N):
    onehot.append([cv(i, c) for c in range(4)])
    onehot.extend([-cv(i, c), -cv(i, e)] for c, e in combinations(range(4), 2))
assumptions = [[cv(n+i, c) for i, c in enumerate(s)] for s in reps]

def negative_certificate(g):
    # Independent of the encoding, the symmetry reductions and the colour SAT.
    dist = dict(nx.all_pairs_shortest_path_length(g))
    def compat(r):
        h = nx.Graph()
        h.add_nodes_from(range(N))
        h.add_edges_from((i, j) for i, j in pairs if dist[i][j] > r)
        return h
    ca, cb = compat(2), compat(3)
    cycles, masks = [], []
    nb = cases = 0
    for B in chain([()], nx.enumerate_all_cliques(cb)):
        nb += 1
        left = set(range(N)).difference(B)
        for A in nx.find_cliques(ca.subgraph(left)) if left else [()]:
            cases += 1
            rest = left.difference(A)
            deleted = sum(1 << v for v in set(range(N)).difference(rest))
            if any(not (m & deleted) for m in masks):
                continue
            cycle = next((c for c in nx.cycle_basis(g.subgraph(rest)) if len(c) % 2), None)
            assert cycle is not None, ("bipartite residual", A, B)
            assert len(set(cycle)) == len(cycle) and all(
                g.has_edge(cycle[t-1], v) for t, v in enumerate(cycle))
            cycles.append(cycle)
            masks.append(sum(1 << v for v in cycle))
    print("NEGATIVE CERTIFICATE: eligible_B, cases, odd_cycles =", nb, cases, cycles,
          flush=True)
    print("For each (B,maximal A), use the first listed cycle disjoint from A union B.")

def digits(w):
    return "".join(map(str, w))

synth = Solver(name="m22", bootstrap_with=clauses)
print("core states, initial synthesis variables, clauses:", len(states), pool.top,
      len(clauses), flush=True)
del clauses, memo
hist = Counter()
best = 109
tested = blockers = total_lits = 0
status = "time budget; inconclusive"
while monotonic() < deadline:
    synth.conf_budget(300)
    ans = synth.solve_limited()
    if ans is None:
        continue
    if not ans:
        status = "synthesis UNSAT: exclusion at cap order 18 only"
        break
    model = set(synth.get_model())
    edges = [(i, j) for i, j in cap_pairs if E[i][j] in model]
    cap = nx.Graph()
    cap.add_nodes_from(range(n))
    cap.add_edges_from(edges)
    assert nx.is_connected(cap) and all(cap.degree(i) == (2 if i < 4 else 3)
                                        for i in range(n))
    g = cap.copy()
    g.add_edges_from(fixed)
    assert len(g) == N and all(d == 3 for _, d in g.degree())
    distances = dict(nx.all_pairs_shortest_path_length(g, cutoff=3))
    close = {(i, j): distances[i].get(j, 4) for i, j in pairs}
    assert all((D[r][i][j] in model) == (d <= r)
               for (i, j), d in close.items() for r in (1, 2, 3))
    conflicts = [[-cv(i, c), -cv(j, c)] for (i, j), d in close.items()
                 for c, r in enumerate(radii) if d <= r]
    cuts, surviving = set(), []
    with Solver(name="m22", bootstrap_with=onehot + conflicts) as colour:
        for s, pins in zip(reps, assumptions):
            if not colour.solve(assumptions=pins):
                continue
            m = set(colour.get_model())
            w = tuple(next(c for c in range(4) if cv(i, c) in m) for i in range(N))
            assert w[n:] == s
            assert all(w[i] != w[j] or d > radii[w[i]] for (i, j), d in close.items())
            if not surviving:
                witness = w
            surviving.extend((s, swap(s)))
            # The swapped full witness gives exactly the same clause.
            cut = {D[radii[w[i]]][i][j] for i, j in pairs if w[i] == w[j]}
            cut.discard(-1)
            assert cut.isdisjoint(model)
            cuts.add(tuple(sorted(cut)))
    score = len(surviving)
    tested += 1
    hist[score] += 1
    if score == 0:
        print("CANDIDATE CAP EDGES", edges, "SEAMS", fixed[-4:], flush=True)
        negative_certificate(g)
        status = "certified counterexample"
        break
    if score < best:
        best = score
        print("new minimum", best, "candidate", tested, "cap edges", edges,
              "seams", fixed[-4:], "witness", digits(witness),
              "108-state mask (lex order; low bit first)",
              hex(sum(1 << states.index(s) for s in surviving)), flush=True)
    for cut in sorted(cuts):
        synth.add_clause(cut)
    blockers += len(cuts)
    total_lits += sum(map(len, cuts))
    if total_lits >= 4_000_000:
        status = "clause-storage budget; inconclusive"
        break
print("STOP:", status, "caps fully scored:", tested, "distinct witness clauses:", blockers,
      "blocker literals:", total_lits, "survivor histogram:", sorted(hist.items()),
      "elapsed seconds:", round(monotonic()-start, 2), flush=True)
synth.delete()
```
