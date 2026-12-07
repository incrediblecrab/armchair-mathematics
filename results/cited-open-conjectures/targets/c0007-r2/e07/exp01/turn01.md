```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import comb
import networkx as nx
from pysat.solvers import Solver

def ordered_clauses(n, k):
    pairs = list(combinations(range(n), 2))
    edge = {p: i + 1 for i, p in enumerate(pairs)}
    K = [[-edge[p] for p in combinations(q, 2)]
         for q in combinations(range(n), k)]
    A = [[edge[a,f], edge[b,f], edge[b,e], edge[c,e], edge[c,d]]
         for a,b,c,d,e,f in combinations(range(n), 6)]
    return pairs, K, A

M = int("ac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c", 16)
pairs, K, A = ordered_clauses(24, 5)
def red(i):
    return (M >> (i-1)) & 1
print("24-vertex recount (red edges, K5/tested, AP6/tested):",
      M.bit_count(), sum(all(red(-u) for u in q) for q in K), len(K),
      sum(not any(red(u) for u in q) for q in A), len(A), flush=True)
assert M >> len(pairs) == 0

# Each root has 7 blue neighbours outside the red K4. Nonzero masks
# are forced by K5 avoidance. Each singleton class, together with its
# omitted root, is a blue clique, so the class has at most four members.
bits = (1,2,4,8)
multi = [m for m in range(1,16) if m.bit_count() >= 2]
maps = [tuple(sum(p[i] for i in range(4) if m & (1 << i))
              for m in range(16)) for p in permutations(bits)]
orbit = set()
raw = Counter()
for t in range(5,8):  # at most 16 singletons; total excess weight 28-21=7
    for D in combinations_with_replacement(multi, t):
        if sum(m.bit_count()-1 for m in D) != 7:
            continue
        s = tuple(7-sum(bool(m & b) for m in D) for b in bits)
        if min(s) < 0 or max(s) > 4 or sum(s)+t != 21:
            continue
        seq = D + tuple(b for b,c in zip(bits,s) for _ in range(c))
        profile = tuple(sorted(s, reverse=True))
        raw[profile] += 1
        orbit.add((profile, min(tuple(sorted(p[m] for m in seq)) for p in maps)))
Ts = sorted(orbit, key=lambda v: (tuple(-i for i in v[0]), v[1]))
print("raw labelled mask multisets by singleton profile:", sorted(raw.items(), reverse=True))
print("orbits by profile:", Counter(p for p,_ in Ts))
good2, marked = [], 0
for i,(profile,seq) in enumerate(Ts):
    h = [sum((m & (a|b)) == (a|b) for m in seq) for a,b in combinations(bits,2)]
    if max(h) <= 2:
        good2.append(i)
    stab = [p for p in maps if tuple(sorted(p[m] for m in seq)) == seq]
    marks = sorted({min(p[m] for p in stab) for m in seq if m.bit_count() >= 2})
    marked += len(marks)
    print(i, "mask multiplicities", sorted(Counter(seq).items()),
          "common-blue", h, "inequivalent nonsingleton marks", marks)
print("conditional on common-blue <=2:", good2, "; all nonsingleton-mark orbits:", marked, flush=True)

# At 212 edges the special root choice does not need a SAT assumption.
# The degree-16 vertex v has eight blue neighbours, hence a red pair x,y
# among them (no blue K6). Both have degree 17. Outside {x,y}, each
# has 16 red neighbours, so at least 16+16-23=9 are common. None is v.
# These common neighbours also contain a red pair, completing the root.
assert 24-16 >= 6 and 2*(17-1)-23 >= 6

# Regenerate the 12-vertex common-red-neighbour sides directly from the
# ordered clauses. Block only edge assignments, not auxiliary variables.
pairs, K, A = ordered_clauses(12, 3)
clauses = K + A
blocks, representatives = [], []
hist = Counter()
with Solver(name="g4", bootstrap_with=clauses) as s:
    while s.solve():
        pos = {i for i in s.get_model() if i > 0}
        mask = sum(1 << (i-1) for i in pos)
        assert all(any(-u not in pos for u in q) for q in K)
        assert all(any(u in pos for u in q) for q in A)
        block = [-i if i in pos else i for i in range(1,len(pairs)+1)]
        blocks.append(block)
        s.add_clause(block)
        G = nx.Graph()
        G.add_nodes_from(range(12))
        G.add_edges_from(pairs[i-1] for i in pos)
        for j,(H,rep) in enumerate(representatives):
            if nx.is_isomorphic(G,H):
                break
        else:
            j = len(representatives)
            representatives.append((G,mask))
        hist[j] += 1
print("12-sides: ordered count", len(blocks), "unordered representatives (red mask, ordered multiplicity):",
      [(hex(m),hist[j]) for j,(_,m) in enumerate(representatives)], flush=True)

base = clauses + blocks
with Solver(name="g3", bootstrap_with=base, with_proof=True) as s:
    assert not s.solve()
    proof = s.get_proof()
with Solver(name="m22", bootstrap_with=base) as check:
    additions, empty = 0, False
    for line in proof:
        if line.startswith("d"):
            continue
        q = list(map(int,line.split()))
        assert q.pop() == 0
        assert not check.propagate(assumptions=[-u for u in q])[0], ("non-RUP", additions)
        check.add_clause(q)
        additions += 1
        empty |= not q
    assert empty or not check.propagate()[0]
print("12-side list completeness: checked RUP additions", additions, flush=True)
```
