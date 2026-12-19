```python
from itertools import combinations, product
from collections import Counter, defaultdict

# At lift length 1, P has no effect. Enumerate bases instead of guessing
# the unspecified eight-vertex arc list. Normalize the three light cross
# arcs to 4+i -> i (i=0,1,2).
#
# Justification: write r,s for the numbers of high-out, high-in vertices.
# No (3,3) gives r+s>=8. Counting arcs by tail/head class gives
# 24+max(r,s) <= |A| = 55-3*(r+s)-q, with seven heavy arcs.
# Hence r+s=8, the classes partition V, and q+max(r,s)<=7.
# The smaller class of size b needs at least b*(4-b) light cross arcs
# by looplessness. This excludes b=1,2,3; b=0 excludes heavy arcs.
# Thus r=s=4, q<=3. At length 1, strong 3-connectivity forces q=3
# with distinct tails and heads, or <=2 vertices cover all light cross arcs.

R, C = tuple(range(4)), tuple(range(4, 8))
V = set(R+C)
cuts = []
for S in combinations(range(8), 2):
    W = sorted(V-set(S))
    for j in range(1, len(W)):
        for U in combinations(W, j):
            cuts.append((U, set(W)-set(U)))
allcuts = (1 << len(cuts))-1
cross = {(u,v): sum(1 << i for i,(U,B) in enumerate(cuts)
                     if u in U and v in B)
         for u in V for v in V if u != v}

def cover(arcs):
    seen = multiple = 0
    for e in arcs:
        multiple |= seen & cross[e]
        seen |= cross[e]
    return seen, multiple

# Internal R arcs lack exactly one incoming arc to each matched R
# vertex; internal C arcs lack one outgoing arc from each matched C.
internal = {(u,v) for part in (R,C) for u in part for v in part if u!=v}
light = {(4+i,i) for i in range(3)}
choices = list(product(*[[j for j in R if i!=j] for i in range(3)]))
heavies = defaultdict(list)
for H in combinations(product(R,C), 7):
    key = (tuple(sum(u==x for u,v in H) for x in R),
           tuple(sum(v==x for u,v in H) for x in C))
    heavies[key].append(H)

counts, forest_counts, examples = Counter(), Counter(), {}
for a,b in product(choices, repeat=2):
    missing = {(a[i],i) for i in range(3)} | {(4+i,4+b[i]) for i in range(3)}
    fixed = (internal-missing) | light
    key = (tuple(1+a.count(j) for j in R), tuple(1+b.count(j) for j in R))
    seen0,mul0 = cover(fixed)
    for H in heavies[key]:
        seen,mul = seen0,mul0
        for e in H:
            mul |= seen & cross[e]
            seen |= cross[e]
        if seen != allcuts:
            counts["not strongly 3-connected"] += 1
            continue
        singles = seen & ~mul
        crit = sum(bool(singles & cross[e]) for e in H)
        counts[crit] += 1
        reached = {0}
        for _ in range(7):
            for u,v in H:
                if u in reached or v in reached:
                    reached.update((u,v))
        if len(reached)==8:  # connected with seven edges, hence a tree
            forest_counts[crit] += 1
            examples.setdefault(crit, (sorted(missing), list(H)))
print("length 1; normalized labelled bases by number of critical heavy arcs:", dict(counts))
print("strongly 3-connected with heavy tree:", sorted(forest_counts.items()))
for j in sorted({min(examples), max(examples)}):
    print("example with", j, "critical heavy arcs: missing internal arcs, heavy arcs =", examples[j])
print("exact cuts checked per base:", len(cuts))
```
