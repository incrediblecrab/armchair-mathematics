```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
import networkx as nx

# Generate colored tree types. The labeled-forest count below independently
# checks the enumeration, including isolates and color-reversing symmetries.
types = defaultdict(dict)
for n in range(1, 13):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in trees:
        colors = nx.single_source_shortest_path_length(G, next(iter(G)))
        for flip in (0, 1):
            side = {v: (dist + flip) % 2 for v, dist in colors.items()}
            @lru_cache(None)
            def rooted(v, parent):
                children = [rooted(w, v) for w in G[v] if w != parent]
                codes = sorted(k for k, _ in children)
                aut = prod(a for _, a in children) * prod(
                    factorial(c) for c in Counter(codes).values())
                return str(side[v]) + "(" + "".join(codes) + ")", aut
            roots = [rooted(v, None) for v in G]
            key, stab = min(roots)
            if key in types[n]:
                continue
            rows = sorted(v for v in G if side[v] == 0)
            cols = sorted(v for v in G if side[v] == 1)
            if max(len(rows), len(cols)) > 7:
                continue
            masks = tuple(sum(1 << cols.index(w) for w in G[v]) for v in rows)
            aut = stab * sum(k == key for k, _ in roots)
            types[n][key] = (key, masks, len(cols), aut)

def forests():
    for a in range(1, 5):
        for b in range(a, (14-a)//2 + 1):
            c = 14-a-b
            for ts in product(*(types[n].values() for n in (a, b, c))):
                keys = [t[0] for t in ts]
                if (a == b and keys[0] > keys[1]) or (b == c and keys[1] > keys[2]):
                    continue
                if sum(t[2] for t in ts) != 7:
                    continue
                F, pieces, col = [], [], 0
                for _, masks, nc, _ in ts:
                    row = len(F)
                    F.extend(mask << col for mask in masks)
                    pieces.append((range(row, len(F)), range(col, col+nc)))
                    col += nc
                aut = prod(t[3] for t in ts) * prod(
                    factorial(c) for c in Counter(keys).values())
                assert factorial(7)**2 % aut == 0
                yield tuple(F), pieces, factorial(7)**2 // aut

def labeled_tree(r, s):
    if min(r, s) == 0:
        return int(r+s == 1)
    return r**(s-1) * s**(r-1)

@lru_cache(None)
def ordered_forests(r, s, t):
    if t == 0:
        return int(r == s == 0)
    return sum(comb(r, i)*comb(s, j)*labeled_tree(i, j)*
               ordered_forests(r-i, s-j, t-1)
               for i in range(r+1) for j in range(s+1) if i+j)

def transpose(F):
    return tuple(sum(1 << i for i, v in enumerate(F) if v >> j & 1)
                 for j in range(7))

# Row leaf x with sole high neighbor y. For a witness X x W let q=|X|.
# T=complement(W) has q+2 columns, contains all four low neighbors of x,
# and omits y. If q<=4 then T has at most two high columns: no other
# row in X can be low (every low row has at least three high neighbors).
# For fixed high part Z of T, count how many other high rows could fit.
#
# Two high rows with identical full support and a high neighbor cannot
# occur: for their common heavy column j, any witness of one entry has
# the twin outside X. If |W|>1, adding the twin and removing j gives
# a forbidden zero rectangle of size sum 12. If |W|=1, j has degree <=4.
# Isolates of F are NOT subjected to this distinct-support restriction.
def leaf_waste(F, x, maxq):
    y = F[x]
    assert y.bit_count() == 1
    groups = Counter(v for i, v in enumerate(F) if i != x)
    for q in range(2, maxq+1):  # q=1 would give |T|=3 for four neighbors
        for Z in range(128):
            if Z & y:
                continue
            L = q+2-Z.bit_count()
            if not 4 <= L <= 7:
                continue
            available = 0
            for v, multiplicity in groups.items():
                m = 5-v.bit_count()
                if v & ~Z or not 0 <= m <= L:
                    continue
                available += min(multiplicity, comb(L, m)) if v else multiplicity
            if available >= q-1:
                return q-2
    return maxq-1  # q>=maxq+1

counts, residual_shapes, final_shapes = Counter(), Counter(), Counter()
survivors = []
labeled = 0
for F, pieces, weight in forests():
    labeled += weight
    counts["all"] += 1
    Ft = transpose(F)
    assert sum(v.bit_count() for v in F) == 11
    if max(v.bit_count() for v in F+Ft) > 4:
        counts["fail_mixed_matching_degree"] += 1
        continue
    sizes = tuple(len(R)+len(C) for R, C in pieces)
    # A row spends |W|-1 of its nine nonneighbors for an incident edge;
    # a column spends |X|-1. At a shared endpoint these sets are disjoint.
    # Each edge therefore spends 10, and a tree on v vertices has slack 10-v.
    if max(sizes) > 10:
        counts["fail_component_capacity"] += 1
        continue
    for maxq in (3, 4):
        rw = [leaf_waste(F, i, maxq) if m.bit_count()==1 else 0
              for i, m in enumerate(F)]
        cw = [leaf_waste(Ft, j, maxq) if m.bit_count()==1 else 0
              for j, m in enumerate(Ft)]
        if any(sum(rw[i] for i in R)+sum(cw[j] for j in C) > 10-v
               for (R, C), v in zip(pieces, sizes)):
            counts[f"fail_joint_leaf_budget_q_le_{maxq}"] += 1
            break
        if maxq == 3:
            residual_shapes[sizes] += 1
    else:
        survivors.append(F)
        final_shapes[sizes] += 1

expected = ordered_forests(7, 7, 3)
assert 6*labeled == expected
assert counts["all"] == sum(n for k,n in counts.items() if k != "all") + len(survivors)
print("colored forest classes and first failures:", dict(counts))
print("labeled forests (two independent counts):", labeled, expected//6)
print("after q<=3 test, by component orders:", sorted(residual_shapes.items()))
print("after q<=4 test:", len(survivors), sorted(final_shapes.items()))
print("surviving high-row masks:", survivors[:100])
print("completed forest screens:", counts["all"], "timeouts:", 0)
```
