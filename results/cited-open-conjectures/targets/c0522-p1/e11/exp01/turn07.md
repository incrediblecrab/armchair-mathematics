```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import networkx as nx

# Root xy, x on the five-side, y on the seven-side B.
# Every H-neighbor of y inside B is also an H-neighbor of x.
# Consequently d_{H[B]}(y) <= c, where c is the minimum H-codegree
# on G-edges. Test all three root codegrees in the proposed c<=2 branch.

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def match_counts(h):
    g = [sum(1 << j for j in range(7) if i != j and not h.has_edge(i,j))
         for i in range(7)]
    @cache
    def p(s):
        if not s:
            return 1
        b = s & -s
        t = s ^ b
        return sum(p(t ^ (1 << j)) for j in bits(t & g[b.bit_length()-1]))
    return tuple(p(127 ^ (1 << i)) for i in range(7))

# For b in B let m_b be its number of H-neighbors in the 12 outsiders.
# Summing codegrees with the 12-m_b outsider H-nonneighbors requires
# >= c*(12-m_b) two-walks. Middle vertices can be:
#   A: at most 11 incidences into outsiders (8 if b=y);
#   B: at most sum_{j adjacent to b in H[B]} m_j;
#   outsiders: at most 8*m_b (the middle vertex already sees b).
# Substituting ALL m_j at their degree upper bounds is a relaxation:
# it increases this upper bound and decreases the required lower bound.
summary = defaultdict(Counter)
smallD = Counter()
obstructions = Counter()
examples = {}
for h in nx.graph_atlas_g():
    if len(h) != 7:
        continue
    p = match_counts(h)
    D = [i for i in range(7) if p[i]]
    roots = {y for y in D if h.degree(y) <= 2 and
             all(h.degree(i) <= 4 for i in h if i != y)}
    if not roots:
        continue
    aut = list(nx.algorithms.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
    for y in sorted(roots):
        if min(a[y] for a in aut) != y:
            continue
        r = [4 + (i == y) - h.degree(i) for i in h]
        for c in range(h.degree(y),3):
            key = (c,len(D))
            summary[key]["rooted types"] += 1
            ub = [(8 if i == y else 11) + sum(r[j] for j in h[i]) + 8*r[i]
                  for i in h]
            need = [c*(12-ri) for ri in r]
            deficit = [need[i]-ub[i] for i in h]
            if max(deficit) > 0:
                summary[key]["two-walk exclusion"] += 1
            else:
                summary[key]["survive"] += 1
                summary[key]["max internal edges"] = max(
                    summary[key]["max internal edges"], h.number_of_edges())
            if len(D) == 7:
                continue
            # Find a saturated ordinary column giving the strongest short
            # exclusion. Report its upper bound, not a sampled graph.
            sat = [i for i in h if r[i] == 0]
            m = min((ub[i] for i in sat), default=100)
            smallD[c,len(D),m] += 1
            examples.setdefault((c,m), (sorted(h.edges()),y,p,sat))
            # Classify what actually kills each six-column matching: list
            # all minimum-cardinality Tutte barriers, merging no components.
            g = nx.complement(h)
            for b in set(range(7))-set(D):
                six = set(h)-{b}
                found = set()
                for k in range(3):
                    for T in combinations(sorted(six),k):
                        parts = tuple(sorted(len(C) for C in
                            nx.connected_components(g.subgraph(six-set(T)))))
                        if sum(n%2 for n in parts) > k:
                            found.add((k,parts))
                    if found:
                        break
                assert found
                obstructions[tuple(sorted(found))] += 1

print("Necessary minimum-root and two-walk test; counts of rooted isomorphism types:")
for k,v in sorted(summary.items()):
    print("(c, |D|) =", k, dict(v))
print("Non-full D: (c, |D|, smallest saturated-column two-walk upper bound) -> types")
print(sorted(smallD.items()))
print("Non-full D: minimum Tutte barrier types -> number of omitted-column cases",
      sorted(obstructions.items()))
for k,v in sorted(examples.items()):
    print("example (c,bound), (H[B], y, seven deletion counts, saturated columns):", k,v)
```
