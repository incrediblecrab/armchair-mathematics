```python
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

s = (1, 1, 2, 3)
T = list(product(*(range(k + 1) for k in s)))
assert all(tuple(k - x for k, x in zip(s, t)) == T[47-i] for i, t in enumerate(T))

def lobe(n, root_type):
    # i denotes u_i; n+i denotes v_i.
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(((i, (i+1) % n), (n+i, n+(i+2) % n), (i, n+i)))
    r = 1 if root_type == "u1" else n
    a, b = sorted(set(g[0]) - {r})
    g.remove_node(0)
    assert not g.has_edge(a, b)
    g.add_edge(a, b)
    assert nx.is_connected(g) and all(g.degree(v) == 3-(v == r) for v in g)
    return g, r

def table(n, root_type):
    g, r = lobe(n, root_type)
    d = dict(nx.all_pairs_shortest_path_length(g, cutoff=3))
    def var(v, j):
        return 4*(v-1) + j + 1
    clauses = []
    for v in g:
        xs = [var(v, j) for j in range(4)]
        clauses.append(xs)
        clauses.extend([-a, -b] for a, b in combinations(xs, 2))
        for w, dist in d[v].items():
            if v < w:
                clauses.extend([-var(v, j), -var(w, j)] for j in range(4) if dist <= s[j])
    bits = []
    with Minisat22(bootstrap_with=clauses) as solver:
        for t in T:
            assumptions = [-var(v, j) for v, dist in d[r].items()
                           for j in range(4) if dist < t[j]]
            ok = solver.solve(assumptions=assumptions)
            if ok:
                pos = set(x for x in solver.get_model() if x > 0)
                c = {v: next(j for j in range(4) if var(v, j) in pos) for v in g}
                assert all(d[r].get(v, 4) >= t[c[v]] for v in g)
                assert all(v == w or c[v] != c[w] or dist > s[c[v]]
                           for v in g for w, dist in d[v].items())
            bits.append("1" if ok else "0")
    return "".join(bits)

def compatible(f, h):
    return [i for i in range(48) if f[i] == h[47-i] == "1"]

def run():
    seen = []
    groups = defaultdict(list)
    counts = Counter()
    common = set(range(48))
    # Reflection i -> -i identifies root u_(n-1) with root u_1.
    for n in range(5, 82, 2):
        for root_type in ("u1", "v0"):
            key = (n, root_type)
            f = table(*key)
            seen.append((key, f))
            groups[f].append(key)
            for other, h in seen:
                matches = compatible(f, h)
                counts[len(matches)] += 1
                if not matches:
                    print("INCOMPATIBLE:", key, other)
                    print("tables, lexicographic t:", f, h)
                    print("compatibility:", "0"*48)
                    return
            common &= {i for i, bit in enumerate(f) if bit == "1"}
    print("Lobes:", len(seen), "unordered pairs including self:", sum(counts.values()))
    print("Histogram: number of compatible splits -> number of pairs:", sorted(counts.items()))
    for f, keys in groups.items():
        print(f, ":", keys)
    print("Splits working in both orientations for every pair:",
          [T[i] for i in sorted(common) if 47-i in common])

run()
```
