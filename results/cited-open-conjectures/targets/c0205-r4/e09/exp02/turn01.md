```python
from itertools import combinations
from collections import Counter
import networkx as nx

path = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 3)]
V = set(range(14))

def forest_orbits():
    for t in nx.nonisomorphic_trees(7):
        leaves = [v for v in t if t.degree(v) == 1]
        if len(leaves) > 3:
            continue
        colors = nx.bipartite.color(t)
        rows = sorted(v for v in t if colors[v] == 0)
        cols = sorted(set(t) - set(rows))
        if len(rows) < len(cols):
            rows, cols = cols, rows
        if (len(rows), len(cols)) != (4, 3):
            continue
        center = next((v for v in t if t.degree(v) == 3), None)
        name = "P7" if center is None else "arms" + str(tuple(sorted(
            nx.shortest_path_length(t, center, v) for v in leaves)))
        F = set(path) | {(4+i, 4+j) for i,u in enumerate(rows)
                          for j,v in enumerate(cols) if t.has_edge(u,v)}
        maps = []
        for g in nx.isomorphism.GraphMatcher(t, t).isomorphisms_iter():
            maps.append((list(range(4)) + [4+rows.index(g[u]) for u in rows],
                         list(range(4)) + [4+cols.index(g[v]) for v in cols]))
        unused = {(i,j) for i in range(8) for j in range(7)} - F
        reps = []
        while unused:
            f = min(unused)
            orbit = {(a[f[0]], b[f[1]]) for a,b in maps}
            assert orbit <= unused
            unused -= orbit
            reps.append((f,len(orbit)))
        assert sum(w for _,w in reps) == 43
        yield name, F, reps

def mask(it):
    return sum(1 << v for v in it)

def leaf_domain(tail, head, high_rows, high_cols, heavy):
    # X is the three-vertex tail side, Z = X union the two-vertex separator.
    # In the reversed test X is the original three-vertex head side.
    # This projection omits constraints on rows outside X. High degree four
    # is a lower bound, so the exceptional high column is allowed everywhere.
    HC = mask(high_cols)
    LC = mask(V - high_cols)
    fixed = [mask(j for i,j in heavy if i == v) for v in range(14)]
    assert fixed[tail] == 1 << head
    count = 0
    for extra in combinations(sorted(V - {tail,head}), 4):
        Z = mask((tail, *extra))
        def required_light(v):
            own = 1 << v
            if v in high_rows:
                crossing = (1 << head) if v == tail else 0
                if fixed[v] & ~(Z | crossing):
                    return 99
                avail = fixed[v].bit_count() + (LC & Z & ~own).bit_count()
                return 0 if avail >= 4 else 99
            return max(0, 3 - (HC & Z & ~own).bit_count())
        if required_light(tail):
            continue
        need = [required_light(v) for v in extra]
        for a,b in combinations(need, 2):
            # All low rows have the same possible light heads in Z, and
            # their labels are disjoint from the set of low column labels.
            if max(a,b) <= 1 and a+b <= min(2, (LC & Z).bit_count()):
                count += 1
    return count

total = Counter()
for name, F, reps in forest_orbits():
    stats = Counter()
    histogram = Counter()
    for (a,b), weight in reps:
        # Contract f to vertex a. Each mixed matching edge simply names
        # its low endpoint after its high endpoint; no mixed arcs are fixed.
        c = [a if j == b else 8+j-(j>b) for j in range(7)]
        R, C = set(range(8)), set(c)
        H = {(i,c[j]) for i,j in F}
        assert len(H) == 13 and all(i != j for i,j in H)
        left = leaf_domain(0, c[0], R, C, H)
        right = leaf_domain(c[3], 3, C, R, {(j,i) for i,j in H})
        stats["orbits"] += 1
        stats["placements"] += weight
        stats["left_nonempty"] += int(left > 0)
        stats["right_nonempty"] += int(right > 0)
        stats["both_nonempty"] += int(left > 0 and right > 0)
        histogram[left,right] += 1
    total.update(stats)
    print(name, dict(stats), "endpoint domain sizes -> orbits", sorted(histogram.items()))
print("TOTAL", dict(total))
```
