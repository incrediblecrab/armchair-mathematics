```python
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement
from operator import and_
import networkx as nx

def mask(xs):
    return sum(1 << x for x in xs)

def points(m):
    return [x for x in range(36) if m >> x & 1]

full = (1 << 36) - 1
def rot(m, s):
    return ((m << s) & full) | (m >> (36 - s))

# The first run forces two common vertices in all residual triples.
surviving_graphs = []
for g in nx.graph_atlas_g():
    if len(g) != 7 or g.number_of_edges() != 9:
        continue
    E = [mask(e) for e in g.edges()]
    R = {127 ^ (e | f) for e, f in combinations(E, 2) if not e & f}
    if reduce(and_, R).bit_count() < 2:
        continue
    I = mask(nx.isolates(g))
    V = [x for x in g if not (I >> x & 1)]
    assert len(V) == 5 and R == {I | (1 << x) for x in V}
    surviving_graphs.append((V, points(I)))
assert len(surviving_graphs) == 1

# K=C plus the two common points is a full 9-coset. Since sum(C)=0
# mod 36, its residue mod 4 is zero. B=K+{p}; changing p within its
# coset does not change the orbit of B. The five active vertices each
# occur in a forced triple, so they all lie in p's coset.
K = mask(range(0, 36, 4))
cores = [K ^ mask(gap) for gap in combinations(points(K), 2)
         if (sum(points(K)) - sum(gap)) % 36 == 0]
pair_counts = Counter()
case_hist = Counter()
first_failure = None
winners = 0

for C in cores:
    isolated = [1 << x for x in points(K ^ C)]
    for p in (1, 2, 3):
        B = K | (1 << p)
        orbit = [rot(B, s) for s in range(36)]
        L = range(p, 36, 4)
        assert {D ^ C for D in orbit if D & C == C} == {
            (K ^ C) | (1 << x) for x in L}
        for V in combinations(L, 5):
            Y = (K ^ C) | mask(V)
            U = C | Y
            all_edges = [mask(e) for e in combinations(V, 2)]
            shifts = {}
            for missing in all_edges:
                E = [e for e in all_edges if e != missing]
                patterns = E + isolated
                witnesses = []
                for a, b in combinations_with_replacement(patterns, 2):
                    omitted = a | b
                    if omitted not in shifts:
                        S = U & ~omitted  # all outside coordinates absent
                        shifts[omitted] = next(
                            (s for s, D in enumerate(orbit) if D & S == D), None)
                    s = shifts[omitted]
                    witnesses.append(s)
                    kind = tuple(sorted((a.bit_count(), b.bit_count())))
                    pair_counts[kind, s is not None] += 1
                    if first_failure is None and a == b and s is None:
                        first_failure = dict(C=points(C), Y=points(Y), B=points(B),
                                             missing_edge=points(missing),
                                             self_omission=points(a),
                                             intersection=points(U & ~a))
                passed = sum(s is not None for s in witnesses)
                case_hist[passed, len(witnesses) - passed] += 1
                if passed == len(witnesses):
                    winners += 1
                    if winners == 1:
                        print("CERTIFICATE:", points(C), points(Y), points(B),
                              [points(e) for e in E], [points(a) for a in patterns],
                              witnesses, flush=True)

print("Normalized cores:", [points(C) for C in cores])
print("Graph survivors (active, isolated):", surviving_graphs)
print("Embeddings by (maximal pairs passing, failing):", sorted(case_hist.items()))
print("Pair totals by ((omission sizes), passed):", sorted(pair_counts.items()))
print("First failed self-pair:", first_failure)
print("Counterexamples:", winners)
```
