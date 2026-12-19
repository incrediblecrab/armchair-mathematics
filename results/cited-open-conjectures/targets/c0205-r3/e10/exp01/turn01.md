```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
import networkx as nx

# Count labelled 13-vertex cores before connectivity screening. For a fixed
# exceptional vertex, adjoining z from the two deficit vectors is unique.
# The two matching arcs are 0->6 and 1->7. In each light block, the last
# coordinate is z. Process the B block transposed.
def light_block(demands, caps):
    states = {tuple(caps): 1}
    for i, d in enumerate(demands):
        choices = list(combinations([j for j in range(len(caps)) if j != i], d))
        nxt = Counter()
        for v, count in states.items():
            for js in choices:
                if all(v[j] for j in js):
                    w = list(v)
                    for j in js:
                        w[j] -= 1
                    nxt[tuple(w)] += count
        states = nxt
    grouped = Counter()
    for v, count in states.items():
        grouped[tuple(sorted(v[:-1])), v[-1]] += count
    return grouped

@cache
def ordinary(rows, cols):
    if not rows:
        return int(not any(cols))
    ans = 0
    for js in combinations([j for j, c in enumerate(cols) if c], rows[0]):
        w = list(cols)
        for j in js:
            w[j] -= 1
        ans += ordinary(rows[1:], tuple(sorted(w)))
    return ans

@cache
def heavy(rows, rz, cols, cz):
    # First fill the z row, forbidding z->z. All remaining cells are allowed.
    ans = 0
    for js in combinations([j for j, c in enumerate(cols) if c], rz):
        w = list(cols)
        for j in js:
            w[j] -= 1
        ans += ordinary(rows, tuple(sorted(w + [cz])))
    return ans

B = light_block([2, 2, 3, 3, 3, 3, 3], [4]*8)
for exc, orbit, name in [(0, 2, "matched A"), (2, 4, "unmatched A"), (6, 1, "z")]:
    caps = [4]*7
    caps[exc] = 5
    A = light_block([2, 2, 3, 3, 3, 3], caps)
    total = sum(v*u*heavy(r, rz, c, cz)
                for (r, rz), v in B.items() for (c, cz), u in A.items())
    print("order 14 raw cores:", name, "fixed exceptional label", total,
          "all labels in orbit", orbit*total, flush=True)

# Independent small-order control, first stage: generate *all* two-coloured,
# excess-decorated forests up to colour-preserving isomorphism. Use ordinary
# unlabelled tree generation, not a list of previously reported templates.
# Each component has total excess <= n-4. Keep z's two copies distinguished
# when t=1, forbidding adjacency. No matching placement is fixed here.
@cache
def shapes(j):
    gs = [nx.empty_graph(1)] if j == 1 else nx.nonisomorphic_trees(j)
    ans = []
    for g in gs:
        g = nx.convert_node_labels_to_integers(g)
        adj = tuple(tuple(g[i]) for i in range(j))
        col = nx.algorithms.bipartite.color(g)
        ans.append((adj, tuple(col[i] for i in range(j)), tuple(nx.center(g))))
    return ans

def tree_key(adj, centers, labels):
    def rooted(x, p):
        return labels[x], tuple(sorted(rooted(y, x) for y in adj[x] if y != p))
    return min(rooted(x, -1) for x in centers)

def forest_counts(n, a, b, t, e, c):
    r, s = b+t, a+t
    target = (r, s, e-r, e-s, t, t)
    # Index 0: tree excess bound only. Index 1: also require that each
    # individual copy can realize its remaining degree in its light block.
    types = [{}, {}]
    for j in range(1, min(n-4, r+s-c+1)+1):
        for adj, colors, centers in shapes(j):
            for flip in range(2):
                R = tuple(i for i in range(j) if colors[i] == flip)
                C = tuple(i for i in range(j) if colors[i] != flip)
                if len(R) > r or len(C) > s:
                    continue
                for er in range(min(e-r, n-4-j)+1):
                    for ec in range(min(e-s, n-4-j-er)+1):
                        for xr, xc in product(combinations_with_replacement(R, er),
                                              combinations_with_replacement(C, ec)):
                            delta = [1]*j
                            for v in xr+xc:
                                delta[v] += 1
                            for zr, zc in product((-1,)+R if t else (-1,),
                                                  (-1,)+C if t else (-1,)):
                                if zr >= 0 and zc in adj[zr]:
                                    continue
                                lab = [(int(i in C), delta[i], int(i in (zr, zc)))
                                       for i in range(j)]
                                key = tree_key(adj, centers, lab)
                                sig = (len(R), len(C), er, ec, int(zr >= 0), int(zc >= 0))
                                types[0][key] = sig
                                if (all(0 <= 3+delta[i]-len(adj[i]) <= b-1+(i == zr) for i in R)
                                    and all(0 <= 3+delta[i]-len(adj[i]) <= a-1+(i == zc) for i in C)):
                                    types[1][key] = sig

    def multisets(lib):
        hist = Counter(lib.values())
        # Coefficient of the multiset generating function, via its
        # logarithmic derivative. Repeated isomorphic components are allowed.
        @cache
        def rec(k, need):
            if k == 0:
                return int(not any(need))
            if k == 1:
                return hist[need]
            out = 0
            for sig, mult in hist.items():
                for rep in range(1, k+1):
                    rem = tuple(x-rep*y for x, y in zip(need, sig))
                    if min(rem) >= 0:
                        out += mult*rec(k-rep, rem)
            assert out % k == 0
            return out//k
        return rec(c, target)
    return tuple(map(multisets, types))

for n in range(10, 15):
    totals = [0, 0]
    for a in range(4, n//2+1):
        for b in range(a, n-a+1):
            t = n-a-b
            for c in range(1, n+t):
                h = n+t-c
                for q in range(max(0, 3-t), min(3*a, h)+1):
                    e = h-q-3*t
                    if e < b+t or 2*e > c*(n-4):
                        continue
                    assert t <= 1
                    if n == 14 and (a,b,t,q,h) != (6,7,1,2,13):
                        continue
                    counts = forest_counts(n,a,b,t,e,c)
                    print("forest control (n,a,b,t,q,h):", (n,a,b,t,q,h),
                          "component bound / plus local degree capacity:", counts, flush=True)
                    totals = [x+y for x,y in zip(totals, counts)]
    print("order", n, "forest totals at these two explicit stages:", totals, flush=True)
```
