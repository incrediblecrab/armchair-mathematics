```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import networkx as nx
import numpy as np

def port(g):
    (p,) = [v for v, d in g.degree() if d == 2]
    return p

def candidates(n, graphs):
    if n == 4:
        yield nx.complete_graph(4)
    elif n % 2 == 0:
        # In reverse, delete a non-cut vertex and join two of its neighbors.
        # Some neighbor pair is nonadjacent unless the component is K4.
        for g in graphs[n-1]:
            p = port(g)
            for a, b in g.edges():
                if p in (a, b):
                    continue
                h = g.copy()
                h.remove_edge(a, b)
                h.add_edges_from([(a, n-1), (b, n-1), (p, n-1)])
                yield h
    else:
        # Nontriangle port: suppress it to obtain a simple cubic graph.
        for g in graphs[n-1]:
            for a, b in g.edges():
                h = g.copy()
                h.remove_edge(a, b)
                h.add_edges_from([(a, n-1), (b, n-1)])
                yield h
        # Triangle port, distinct outside neighbors: contract the triangle.
        for g in graphs.get(n-2, ()):
            p = port(g)
            a, b = g[p]
            x, y = n-2, n-1
            h = g.copy()
            h.remove_edges_from([(p, a), (p, b)])
            h.add_edges_from([(p, x), (p, y), (x, y), (x, a), (y, b)])
            yield h
        # Triangle port, common outside neighbor: delete the pendant diamond.
        for g in graphs.get(n-4, ()):
            q = port(g)
            p, a, b, x = range(n-4, n)
            h = g.copy()
            h.add_edges_from([(p, a), (p, b), (a, b), (a, x), (b, x), (x, q)])
            yield h

def nonisomorphic(n, stream):
    buckets = defaultdict(list)
    for g in stream:
        assert set(g) == set(range(n)) and nx.is_connected(g)
        assert not nx.number_of_selfloops(g)
        assert sorted(dict(g.degree()).values()) == [2]*(n % 2) + [3]*(n - n % 2)
        A = nx.to_numpy_array(g, nodelist=range(n), dtype=np.int64)
        W = A
        diag = []
        for k in range(2, n+1):
            W = W @ A
            diag.append(W.diagonal())
        sig = [tuple(map(int, row)) for row in zip(*diag)]
        nx.set_node_attributes(g, dict(enumerate(sig)), "sig")
        bucket = buckets[tuple(sorted(sig))]
        # Walk counts only filter candidates; merging requires exact isomorphism.
        if not any(nx.is_isomorphic(g, h, node_match=lambda x,y: x["sig"] == y["sig"])
                   for h in bucket):
            bucket.append(g)
    return [g for bucket in buckets.values() for g in bucket]

def table_evaluator(n):
    # Bit m of X[v] is the color of v in the assignment with black mask m.
    allbits = (1 << (1 << n)) - 1
    X = [(allbits // ((1 << (1 << v)) + 1)) << (1 << v) for v in range(n)]
    weight = [0]*(n+1)
    for m in range(1 << n):
        weight[m.bit_count()] |= 1 << m
    ok = {(a,b,c): (X[a] ^ X[b]) | (X[a] ^ X[c])
          for a,b,c in combinations(range(n), 3)}

    def evaluate(g):
        p = port(g)
        alive = X[p]
        for v in g:
            for a,b in combinations(g[v], 2):
                alive &= ok[tuple(sorted((v,a,b)))]
        a,b = g[p]
        neighbor_black = X[a] | X[b]
        rows = (alive & ~neighbor_black, alive & neighbor_black)
        return tuple(tuple(2*k-n for k in range(n+1) if row & weight[k]) for row in rows)
    return evaluate

def flags(t):
    return (1 in t[0] or 1 in t[1], -1 in t[0])

graphs, reps, frequencies = {}, {}, Counter()
for n in range(4, 14):
    graphs[n] = nonisomorphic(n, candidates(n, graphs))
    if n % 2 == 0:
        assert len(graphs[n]) == {4:1, 6:2, 8:5, 10:19, 12:85}[n]
        continue
    evaluate = table_evaluator(n)
    classes, local = Counter(), Counter()
    triangles = 0
    for g in graphs[n]:
        p = port(g)
        a,b = g[p]
        triangles += int(g.has_edge(a,b))
        t = evaluate(g)
        classes[flags(t)] += 1
        local[t] += 1
        frequencies[t] += 1
        if t not in reps:
            reps[t] = (n, p, sorted((min(u,v), max(u,v)) for u,v in g.edges()))
    print("n, branches, triangle ports, M only, F only, both, neither, distinct tables:",
          n, len(graphs[n]), triangles, classes[True,False], classes[False,True],
          classes[True,True], classes[False,False], len(local), flush=True)

def black_hub_spectrum(ts):
    # At most one port may be black; if black, its internal load must be zero.
    out = set()
    for black_index in (-1, 0, 1, 2):
        choices = [t[0] if i == black_index else {-d for row in t for d in row}
                   for i,t in enumerate(ts)]
        out.update(1 + sum(ds) for ds in product(*choices))
    return out

def independent_check(ts):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    G = nx.Graph()
    G.add_node(0)
    offset = 1
    for t in ts:
        n,p,edges = reps[t]
        G.add_edges_from((offset+a, offset+b) for a,b in edges)
        G.add_edge(0, offset+p)
        offset += n
    N = len(G)
    assert nx.is_connected(G) and all(d == 3 for _,d in G.degree()) and N % 2 == 0
    clauses = []
    for v in G:
        for a,b in combinations(G[v], 2):
            c = [v+1, a+1, b+1]
            clauses.extend([c, [-x for x in c]])
    answers = {}
    for k in (N//2, N//2+1):
        card = CardEnc.equals(lits=list(range(1,N+1)), bound=k, top_id=N,
                              encoding=EncType.seqcounter)
        with Solver(name="m22", bootstrap_with=clauses + card.clauses) as s:
            answers[k] = "SAT" if s.solve() else "UNSAT"
    print("candidate N, edges, tables, independent black-count checks:",
          N, sorted(tuple(sorted(e)) for e in G.edges()), ts, answers, flush=True)
    assert all(v == "UNSAT" for v in answers.values())

bad = {t for t in reps if not any(flags(t))}
print("total branches, distinct tables, exact target branches:",
      sum(frequencies.values()), len(reps), frequencies[((), (-1,))])
for t in sorted(bad):
    print("neither M nor F: table, multiplicity, representative (n,port,edges):",
          t, frequencies[t], reps[t])

mins, bad_mins = Counter(), Counter()
for ts in combinations_with_replacement(sorted(reps), 3):
    spec = black_hub_spectrum(ts)
    best = min(map(abs, spec), default=None)
    mins[best] += 1
    if any(t in bad for t in ts):
        bad_mins[best] += 1
    if best not in (0, 2):
        independent_check(ts)
print("unordered table triples by minimum |D|:", dict(mins))
print("triples containing a neither-M-nor-F table by minimum |D|:", dict(bad_mins))
```
