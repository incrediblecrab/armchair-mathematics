```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
import networkx as nx

# Work with holes (complements of words). A four-label hole forces all
# holes into its 16 subsets, so a 17-word downset has only sizes 0,1,2,3.
atlas = nx.graph_atlas_g()
graphs = {k: [g for g in atlas if len(g) == k and g.number_of_edges() <= 16-k]
          for k in range(5, 8)}
buckets = defaultdict(list)
for g in graphs[7]:
    for d in range(3):  # Minimum degree on 8 vertices with <=8 edges is <=2.
        if g.number_of_edges() + d > 8:
            continue
        for ns in combinations(range(7), d):
            h = g.copy()
            h.add_node(7)
            h.add_edges_from((7, v) for v in ns)
            if min(dict(h.degree()).values()) != d:
                continue
            sig = tuple(sorted((h.degree(v), tuple(sorted(h.degree(i) for i in h[v])))
                               for v in h))
            if not any(nx.is_isomorphic(h, q) for q in buckets[sig]):
                buckets[sig].append(h)
graphs[8] = [g for bucket in buckets.values() for g in bucket]

def mask(xs):
    return sum(1 << x for x in xs)

W = [s for s in range(256) if s.bit_count() == 4]
allw = (1 << len(W))-1
possible = [sum(1 << i for i, w in enumerate(W) if not w & h)
            for h in range(256)]
incidence = [sum(1 << i for i, w in enumerate(W) if w >> v & 1)
             for v in range(8)]
def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b

families, survived, covers = Counter(), Counter(), Counter()
systems = set()
examples = {}
for k in range(5, 9):
    for g in graphs[k]:
        pairs = [mask(e) for e in g.edges()]
        need = 16-k-len(pairs)
        if need < 0:
            continue
        tri = [mask(t) for t in combinations(range(k), 3)
               if all(g.has_edge(i, j) for i, j in combinations(t, 2))
               and all(mask(t) & p for p in pairs)]
        for triples in combinations(tri, need):
            if any((a | b).bit_count() > 4 for a, b in combinations(triples, 2)):
                continue
            holes = [0] + [1 << i for i in range(k)] + pairs + list(triples)
            assert len(holes) == 17
            families[k] += 1
            maximal = [a for a in holes if not any(a != b and a & b == a for b in holes)]
            unions = {a | b for a in maximal for b in maximal}
            assert max(x.bit_count() for x in unions) <= 4
            constraints = sorted((possible[h] for h in unions),
                                 key=int.bit_count)
            forced = reduce(or_, (c for c in constraints if c.bit_count() == 1), 0)
            seen = set()
            solutions = set()
            def visit(selected):
                if selected in seen or selected.bit_count() > 8:
                    return
                seen.add(selected)
                counts = [(selected & iv).bit_count() for iv in incidence]
                if max(counts) > 4:  # At most four distinct translates contain a label.
                    return
                remaining = [c for c in constraints if not c & selected]
                if not remaining:
                    # Keep inclusion-minimal covers; every realization contains one.
                    if all(any((c & selected) == b for c in constraints)
                           for b in bits(selected)):
                        solutions.add(selected)
                    return
                allowed = allw
                for d, iv in zip(counts, incidence):
                    if d == 4:
                        allowed &= ~iv
                c = min((c & allowed for c in remaining), key=int.bit_count)
                for b in bits(c):
                    visit(selected | b)
            visit(forced)
            if solutions:
                survived[k] += 1
            for solution in solutions:
                ws = tuple(W[b.bit_length()-1] for b in bits(solution))
                systems.add(ws)
                covers[k, len(ws)] += 1
                examples.setdefault(len(ws), (tuple(sorted(holes)), ws))

print("Family counts (one pair graph per isomorphism class; triple choices labelled within graph):",
      sorted(families.items()))
print("Families surviving translate degree <=4:", sorted(survived.items()))
print("Minimal covers by (singleton count, witness count):", sorted(covers.items()))
print("Distinct labelled witness systems by size:", sorted(Counter(map(len, systems)).items()))
print("Examples as 8-bit integer masks (holes, witnesses):", sorted(examples.items()))
if len(systems) <= 80:
    print("All labelled systems:", sorted(systems))
```
