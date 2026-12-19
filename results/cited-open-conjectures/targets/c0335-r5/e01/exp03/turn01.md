```python
import networkx as nx

SCALE = 10**6
POWER = 32

def complete(n):
    # Breadth-first labels: children 1,2,3 at the root, then two per parent.
    return [-1] + [0 if i <= 3 else (i - 2) // 2 for i in range(1, n)]

def parents(G):
    root = min(G)
    label = {root: 0}
    p = [-1]
    for a, b in nx.bfs_edges(G, root):
        label[b] = len(p)
        p.append(label[a])
    return p

def graph(p):
    return nx.Graph((a, i) for i, a in enumerate(p) if i)

def expand(p):
    deg = [0] + [1] * (len(p) - 1)
    for a in p[1:]:
        deg[a] += 1
    return p + [i for i, d in enumerate(deg) for _ in range(3 - d)]

def rooted_shape(p):
    children = [[] for _ in p]
    for i in range(len(p) - 1, 0, -1):
        children[p[i]].append(tuple(sorted(children[i])))
    return tuple(sorted(children[0]))

def distance_product(p, x):
    # b[i] is the total weight below i. Every edge below the root
    # contributes its subtree weight once to the root's distance sum.
    b = x.copy()
    for i in range(len(p) - 1, 0, -1):
        b[p[i]] += b[i]
    y = [sum(b[1:])]
    for i in range(1, len(p)):
        y.append(y[p[i]] + b[0] - 2 * b[i])
    return y

def bounds(p):
    x = [1] * len(p)
    for _ in range(POWER):
        x = distance_product(p, x)
    y = distance_product(p, x)
    lo = min(SCALE * a // b for a, b in zip(y, x))
    hi = max(-((-SCALE * a) // b) for a, b in zip(y, x))
    return lo, hi

arms = graph([-1, 0, 0, 0, 1, 2])
totals = [[0, 0, 0] for _ in range(7)]
print("All interval endpoints are integers in units of 1/1000000.")
print("Witness vector for every tree: x=D^32 1. Columns are k=0,...,6.")

for m in range(6, 13):
    cp = complete(m)
    diam = nx.diameter(graph(cp))
    seeds = [G for G in nx.nonisomorphic_trees(m)
             if max(dict(G.degree()).values()) == 3 and nx.diameter(G) == diam + 1]
    seeds.sort(key=lambda G: not (m == 6 and nx.is_isomorphic(G, arms)))
    assert m != 6 or nx.is_isomorphic(seeds[0], arms)
    seed_parents = [parents(G) for G in seeds]
    current = seed_parents[:]
    min_gaps, complete_upper, arms_bounds = [], [], []
    for k in range(7):
        n = (m + 2) * 2**k - 2
        direct = complete(n)
        assert len(cp) == n and rooted_shape(cp) == rooted_shape(direct)
        cl, cu = bounds(direct)
        complete_upper.append(cu)
        rivals = []
        for j, p in enumerate(current):
            assert len(p) == n
            sl, su = bounds(p)
            rivals.append((sl, su))
            outcome = 0 if sl > cu else 1 if su < cl else 2
            totals[k][outcome] += 1
            if outcome:
                print("REVERSE" if outcome == 1 else "UNRESOLVED",
                      "m,k,n", (m,k,n), "seed parent list", seed_parents[j],
                      "complete", (cl,cu), "rival", (sl,su))
            if m == 6 and j == 0:
                arms_bounds.append(((cl, cu), (sl, su)))
        if rivals:
            min_gaps.append((min(l for l, u in rivals) - cu,
                             min(u for l, u in rivals) - cl))
        if k < 6:
            cp = expand(cp)
            current = [expand(p) for p in current]
    print("m", m, "complete diameter", diam, "eligible seeds", len(seeds))
    print("  complete upper endpoints:", complete_upper)
    print("  intervals for smallest rival-minus-complete gap:", min_gaps)
    if arms_bounds:
        print("  arms (2,2,1), (complete interval, rival interval):", arms_bounds)
print("Counts by k, as (rival strictly larger, rival strictly smaller, unresolved):", totals)
```
