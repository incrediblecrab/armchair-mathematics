```python
from itertools import combinations, permutations, product
from collections import Counter
import base64, zlib
import networkx as nx
from pysat.solvers import Solver

def edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def encoding(G):
    E = edges(G)
    clauses = []
    for i, e in enumerate(E):
        row = list(range(6*i + 1, 6*i + 7))
        clauses.append(row)
        clauses.extend([-a, -b] for a, b in combinations(row, 2))
        for j, f in enumerate(E[:i]):
            if not set(e).isdisjoint(f):
                colors = range(6)
            elif any(G.has_edge(u, v) for u in e for v in f):
                colors = range(2, 6)
            else:
                continue
            clauses.extend([-(6*i+c+1), -(6*j+c+1)] for c in colors)
    return E, clauses

def verify(G, E, colors):
    assert len(colors) == len(E) == G.number_of_edges()
    for c in range(6):
        M = {e for e, k in zip(E, colors) if k == c}
        V = {v for e in M for v in e}
        assert len(V) == 2*len(M)
        if c >= 2:
            assert set(edges(G.subgraph(V))) == M

seed = 'kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W'
parent = nx.from_graph6_bytes(seed.encode())
assert len(parent) == 44 and all(d == 3 for _, d in parent.degree())

def exceptional(F):
    P = sorted(v for v, d in F.degree() if d == 2)
    if len(P) != 4 or any(d not in (2, 3) for _, d in F.degree()):
        return False
    H = F.copy()
    H.add_edges_from((v, 100+i) for i, v in enumerate(P))
    E, cnf = encoding(H)
    units = []
    for i, (u, v) in enumerate(E):
        if v >= 100:
            units.append([6*i+1])
        elif u in P or v in P:
            units.extend([-(6*i+c+1)] for c in (4, 5))
    with Solver(name='g4', bootstrap_with=cnf+units) as s:
        return not s.solve()

F = parent.subgraph(range(8)).copy()
if not exceptional(F):
    sets = {frozenset([v]) for v in parent}
    for size in range(2, 9):
        sets = {S | {w} for S in sets for u in S for w in parent[u] if w not in S}
    for S in sorted(tuple(sorted(S)) for S in sets):
        H = parent.subgraph(S)
        if H.number_of_edges() == 10 and exceptional(H):
            F = nx.convert_node_labels_to_integers(H, ordering='sorted')
            break
    else:
        raise AssertionError('No exceptional eight-vertex fragment in seed')
P = tuple(sorted(v for v, d in F.degree() if d == 2))
print('Exceptional fragment:', edges(F), 'ports:', P, flush=True)

A = list(nx.isomorphism.GraphMatcher(F, F).isomorphisms_iter())
norm = {p: min(tuple(a[v] for v in p) for a in A) for p in permutations(P)}
print('Port automorphisms:', len({tuple(a[v] for v in P) for a in A}), flush=True)

def ring(frames):
    n = len(frames)
    G = nx.Graph()
    G.add_edges_from((8*i+u, 8*i+v) for i in range(n) for u, v in F.edges())
    for i, p in enumerate(frames):
        j = (i+1) % n
        G.add_edges_from((8*i+p[2+k], 8*j+frames[j][k]) for k in range(2))
    assert len(G) == 8*n and all(d == 3 for _, d in G.degree())
    return G

def ring_key(frames):
    keys = []
    for bits in product(range(2), repeat=3):
        q = []
        for i, p in enumerate(frames):
            l, r = bits[i-1], bits[i]
            q.append(p[l:l+1] + p[1-l:2-l] + (p[2+r], p[3-r]))
        for orientation in (q, [p[2:]+p[:2] for p in reversed(q)]):
            t = tuple(norm[p] for p in orientation)
            keys.extend(t[k:]+t[:k] for k in range(3))
    return min(keys)

def solve_ring(G):
    E, cnf = encoding(G)
    with Solver(name='g4', bootstrap_with=cnf) as s:
        if s.solve():
            positive = {v for v in s.get_model() if v > 0}
            rows = [[c for c in range(6) if 6*i+c+1 in positive] for i in range(len(E))]
            assert all(len(row) == 1 for row in rows)
            colors = [row[0] for row in rows]
            verify(G, E, colors)
            return ''.join(map(str, colors))
    with Solver(name='g4', bootstrap_with=cnf, with_proof=True) as s:
        assert not s.solve()
        proof = '\n'.join(s.get_proof())+'\n'
    dimacs = f'p cnf {6*len(E)} {len(cnf)}\n' + ''.join(' '.join(map(str, c))+' 0\n' for c in cnf)
    print('UNSAT full graph edges:', E)
    for label, data in [('DIMACS', dimacs), ('DRUP', proof)]:
        print(label, 'zlib+base85:', base64.b85encode(zlib.compress(data.encode())).decode(), flush=True)
    raise SystemExit

options = []
for left in combinations(P, 2):
    right = tuple(v for v in P if v not in left)
    options.extend((left+right, left+right[::-1]))
counts = Counter()
for frames in product(options, repeat=3):
    key = ring_key(frames)
    coloring = solve_ring(ring(frames))
    if not counts[key]:
        print('Representative frames / lex-edge coloring:', frames, coloring, flush=True)
    counts[key] += 1
assert sum(counts.values()) == 6**3 * 2**3
print('SAT labeled triangles:', sum(counts.values()), 'distinct decorated-ring orbits:',
      len(counts), 'orbit-size histogram:', sorted(Counter(counts.values()).items()))
```
