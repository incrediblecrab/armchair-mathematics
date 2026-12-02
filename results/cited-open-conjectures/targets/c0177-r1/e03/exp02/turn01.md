```python
from collections import Counter, defaultdict
from itertools import combinations, product
import base64, zlib
import networkx as nx
from pysat.solvers import Minisat22, Glucose4

# In copy k, a_i = 10k+i and b_i = 10k+5+i.
def edge(u, v):
    return tuple(sorted((u, v)))

P = {edge(i, (i+1) % 5) for i in range(5)}
P |= {edge(5+i, 5+(i+2) % 5) for i in range(5)}
P |= {(i, 5+i) for i in range(5)}
F = {e for e in P if not {0, 5}.intersection(e)}
ports = (1, 4, 7, 8)  # a1, a4 | b2, b3
FG = nx.Graph(list(F))
assert sorted(v for v, d in FG.degree() if d == 2) == sorted(ports)
aut = {tuple(ports.index(m[v]) for v in ports)
       for m in nx.isomorphism.GraphMatcher(FG, FG).isomorphisms_iter()}
orders = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
assert len(aut) == 8
assert len({tuple(o[i] for i in p) for o in orders for p in aut}) == 24

def splice(old, offset, o):
    return tuple((old[i], offset+v) for i, v in zip(o, ports))

def shifted(edges, k):
    return {(k+u, k+v) for u, v in edges}

alphabet = "AB23"
radii = (1, 1, 2, 3)
swap = str.maketrans("AB", "BA")
def canon(w):
    return min(w, w.translate(swap))

words = sorted({canon("".join(t)) for t in product(alphabet, repeat=4)})
last = tuple(20+p for p in ports)

# A checked unpinned refutation is required before reporting any hit.
def check_refutation(cnf, edges):
    with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    db = list(cnf)
    additions = []
    for line in proof:
        if line.startswith("d "):
            continue  # Retaining previously verified clauses is sound for RUP.
        nums = list(map(int, line.split()))
        assert nums and nums[-1] == 0
        cl = nums[:-1]
        units = {-x for x in cl}
        conflict = any(-x in units for x in units)
        while not conflict:
            before = len(units)
            for row in db:
                if any(x in units for x in row):
                    continue
                rem = [x for x in row if -x not in units]
                if not rem:
                    conflict = True
                    break
                if len(rem) == 1:
                    units.add(rem[0])
            if len(units) == before:
                break
        assert conflict, ("not RUP", cl)
        additions.append(line)
        db.append(cl)
        if not cl:
            break
    assert additions and db[-1] == []
    print("CHECKED HIT edges:", sorted(edges))
    print("CNF variables, clauses, checked RUP additions:",
          max(abs(x) for cl in cnf for x in cl), len(cnf), len(additions))
    print("RUP lines (zlib+base64):",
          base64.b64encode(zlib.compress("\n".join(additions).encode())).decode())

def test(G):
    vs = sorted(G)
    d = dict(nx.all_pairs_shortest_path_length(G))
    ids = {v: tuple(4*i+c+1 for c in range(4)) for i, v in enumerate(vs)}
    cnf = []
    for v in vs:
        cnf.append(list(ids[v]))
        cnf.extend([-x, -y] for x, y in combinations(ids[v], 2))
    for u, v in combinations(vs, 2):
        for c, r in enumerate(radii):
            if d[u][v] <= r:
                cnf.append([-ids[u][c], -ids[v][c]])

    def witness(model):
        pos = {x for x in model if x > 0}
        classes = [[v for v in vs if ids[v][c] in pos] for c in range(4)]
        assert all(sum(x in pos for x in ids[v]) == 1 for v in vs)
        assert all(d[u][v] > r for group, r in zip(classes, radii)
                   for u, v in combinations(group, 2))
        return {v: alphabet[c] for c, group in enumerate(classes) for v in group}

    with Minisat22(bootstrap_with=cnf) as s:
        if not s.solve():
            check_refutation(cnf, G.edges())
            return None
        w = witness(s.get_model())
        example = "".join(w[v] for v in vs)
        feasible = []
        for t in words:
            pin = [ids[v][alphabet.index(c)] for v, c in zip(last, t)]
            if s.solve(assumptions=pin):
                w = witness(s.get_model())
                assert "".join(w[v] for v in last) == t
                feasible.append(t)
        assert feasible
        return tuple(feasible), example

def run():
    internal = (P - {(0,5), (1,6)}) | shifted(F, 10)
    assert len(internal) == 23
    hist = Counter()
    groups = defaultdict(Counter)
    spectra = Counter()
    common = set(words)
    tightest = None
    tested = skipped = 0
    for i, o in enumerate(orders):
        joins = splice((0,5,1,6), 10, o)
        stage1 = internal | set(joins)
        for j in joins:  # retain the joining-edge mark even for isomorphic first stages
            eligible = [e for e in sorted(internal) if set(j).isdisjoint(e)]
            assert len(eligible) == 19
            for e in eligible:
                for k, q in enumerate(orders):
                    joins2 = splice(j+e, 20, q)
                    E = (stage1 - {j,e}) | shifted(F, 20) | set(joins2)
                    G = nx.Graph(sorted(E))
                    assert len(G) == 26 and len(E) == 39 and all(d == 3 for _, d in G.degree())
                    if not nx.is_connected(G):
                        skipped += 1
                        continue
                    result = test(G)
                    if result is None:
                        print("first joins, second cuts, second joins:", joins, (j,e), joins2)
                        return
                    ts, example = result
                    tested += 1
                    h = len(ts)
                    hist[h] += 1
                    groups[i, "first copy" if e[0] < 10 else "second copy"][h] += 1
                    spectra[ts] += 1
                    common.intersection_update(ts)
                    if tightest is None or h < tightest[0]:
                        tightest = (h, joins, (j,e), joins2, ts, sorted(G), example)

    assert tested+skipped == 684
    print("connected SAT representatives, disconnected, labelled connected:", tested, skipped, tested*64)
    print("port-tuple-count histogram (representatives):", sorted(hist.items()))
    print("distinct ordered canonical spectra:", len(spectra))
    for key, counts in sorted(groups.items()):
        print("first pairing and location of second nonjoining cut:", key,
              "n/min/max:", sum(counts.values()), min(counts), max(counts))
    # Undo the final fresh-fragment symmetry reduction for fixed labelled port words.
    universal = sorted(t for t in common if all(
        canon("".join(t[i] for i in p)) in common for p in aut))
    print("canonical port tuples feasible in EVERY labelled assembly:", universal)
    print("tightest: count, first joins, second cuts, second joins, canonical tuples, vertex order, witness:")
    print(tightest)

run()
```
