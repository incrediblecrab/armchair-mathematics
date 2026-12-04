```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pysat.solvers import Solver

V = tuple(combinations(range(1, 8), 3))
idx = {v: i for i, v in enumerate(V)}
m = [sum(1 << x for x in v) for v in V]
adj = [{j for j in range(35) if not (a & m[j])} for a in m]
assert all(len(s) == 4 for s in adj)
assert max(len(adj[i] & adj[j]) for i, j in combinations(range(35), 2)) == 1

# Lookup by all fifteen adjacency bits, not just by the five required edges.
pairs = tuple(combinations(range(6), 2))
eb = {p: 1 << i for i, p in enumerate(pairs)}
cuts = [sum(eb[i,j] for i,j in pairs if ((s >> i) ^ (s >> j)) & 1)
        for s in range(64)]
bad = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    path = sum(eb[tuple(sorted(e))] for e in zip(p, p[1:]))
    for s, cut in enumerate(cuts):
        bad[path ^ cut].add(s)

omit = {idx[t] for t in [(1,2,3), (1,2,4), (1,5,6), (4,5,6)]}
core = sorted(set(range(35)) - omit)
hist = Counter()
with Solver(name="g4") as sol:
    sol.add_clause([core[0]+1])  # shore exchange
    for q in combinations(core, 6):
        base = sum(1 << h for h, (i,j) in enumerate(pairs) if q[j] in adj[q[i]])
        patterns = bad.get(base, ())
        hist[len(patterns)] += 1
        for s in patterns:
            sol.add_clause([-(v+1) if s >> i & 1 else v+1 for i,v in enumerate(q)])
    sat = sol.solve()
    print("31-vertex core: six-sets by forbidden shore-word count", sorted(hist.items()))
    print("P6-free cut exists:", sat, flush=True)
    if sat:
        print("cut model:", sol.get_model())
print("omitted pair intersection sizes:",
      sorted((m[i] & m[j]).bit_count() for i,j in combinations(omit,2)))

# If both shores are nonempty, fixing cops on opposite shores a,b leaves
# independent sets contained in the base neighbors of b and a respectively.
# If b has <=2 opposite base neighbors, choose one as a (any a if zero):
# at most one vertex remains on a's shore. The residual is a forest.
# Thus genuine 3-cop resistance requires minimum opposite base degree >=3.
# Such a base cut contains an alternating P4. Normalize it by label symmetry.
P = tuple(idx[t] for t in [(1,2,3),(4,5,6),(1,2,7),(3,4,5)])
orb = set()
for p in permutations(range(1,8)):
    orb.add(tuple(idx[tuple(sorted(p[x-1] for x in V[i]))] for i in P))
walks = {(a,b,c,d) for a in range(35) for b in adj[a]
         for c in adj[b]-{a} for d in adj[c]-{b,a}
         if c not in adj[a] and d not in adj[a] and d not in adj[b]}
assert orb == walks
boundary = set.union(*(adj[i] for i in P)) - set(P)
outside = set(range(35)) - set(P) - boundary
# An opposite base edge entirely outside gives an induced base P4 + K2.
# Switching the bipartition turns that six-set into P6.
q = (0,1,2,3,4,5)
base = sum(eb[e] for e in [(0,1),(1,2),(2,3),(4,5)])
assert all(s in bad[base] for s in (0b101010, 0b011010))
counts = Counter(len(adj[i] & boundary) for i in outside)
print("directed induced base P4s in normalized orbit:", len(orb))
print("boundary size:", len(boundary), "outside by boundary degree:", sorted(counts.items()))
print("retained-order upper bound for a P6-free mixed cut with minimum opposite degree 3:",
      4 + len(boundary) + sum(n for d,n in counts.items() if d >= 3))
```
