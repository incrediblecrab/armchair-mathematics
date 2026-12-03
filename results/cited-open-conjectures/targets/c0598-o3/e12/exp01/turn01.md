```python
from itertools import combinations, combinations_with_replacement
import networkx as nx

def core(masks):
    g = nx.cycle_graph(6)
    for v, m in enumerate(masks, 6):
        g.add_node(v)
        g.add_edges_from((i, v) for i in range(v) if m >> i & 1)
    return g

def is_path6(g):
    return sorted(d for _, d in g.degree()) == [1, 1, 2, 2, 2, 2] and nx.is_connected(g)

for name, masks in [('empty', [42,64,164,146,137,0]),
                    ('even', [42,85,242,489,0])]:
    g = core(masks)
    n = len(g)
    neighborhoods = [set(g[v]) for v in range(n)]
    p6 = sum(is_path6(g.subgraph(s)) for s in combinations(range(n), 6))
    assert p6 == 0
    obligations = []
    safe_states = 0
    for a, b in combinations_with_replacement(range(n), 2):
        remaining = set(g) - {a,b} - neighborhoods[a] - neighborhoods[b]
        for k in nx.connected_components(g.subgraph(remaining)):
            safe_states += len(k)
            if nx.is_chordal(g.subgraph(k)):
                obligations.append(sum(1 << v for v in k))

    # Substitute a C6 containing the original pin at each selected vertex.
    # A hit puts an induced hole in this very component, not just somewhere
    # outside the guards. The same selection must work for all states.
    minimal = sorted(s for s in set(obligations)
                     if not any(t != s and t & s == t for t in set(obligations)))
    nbr0 = sum(1 << v for v in g[0])
    def score(s):
        return (5*(s & nbr0).bit_count() + 2*(s & 1), s.bit_count(), s)
    print(name, "pin P6s", p6, "safe (guard multiset; robber) states", safe_states,
          "distinct chordal components", len(set(obligations)),
          "inclusion-minimal masks", minimal)

    # Also compute a version preserving the log's no-dominated-vertex
    # filter and putting every pin on a C6. These are extra constraints,
    # not grounds for claiming UNSAT for the unrestricted question.
    on6 = set()
    for s in combinations(range(n), 6):
        h = g.subgraph(s)
        if all(d == 2 for _, d in h.degree()) and nx.is_connected(h):
            on6.update(s)
    mandatory = set(g) - on6
    main = range(n-1)   # the final zero pin can occupy a separate private block
    for v in main:
        for w in main:
            if v != w and neighborhoods[v] <= neighborhoods[w] | {w}:
                mandatory.add(w if w in neighborhoods[v] else v)
    must = sum(1 << v for v in mandatory)
    for label, required in [('holes', 0), ('strengthened', must)]:
        models = [s for s in range(1 << n) if s & required == required
                  and all(s & t for t in minimal)]
        assert models
        s = min(models, key=score)
        sizes = [6 if s >> v & 1 else 1 for v in range(n)]
        deg = [sum(sizes[w] for w in g[v]) + 2*(sizes[v] == 6) for v in main]
        print(label, "joint module selections", len(models), "chosen pins",
              [v for v in g if s >> v & 1], "main-block degrees", deg)
```
