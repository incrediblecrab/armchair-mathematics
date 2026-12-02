```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import zip_longest
import networkx as nx
import sympy as S

def rooted_shapes(G):
    @cache
    def shape(v, parent):
        return tuple(sorted(shape(w, v) for w in G[v] if w != parent))
    return shape

@cache
def profile(shape):
    return (1,) + tuple(map(sum, zip_longest(
        *(profile(s) for s in shape), fillvalue=0)))

@cache
def prefix(q, m):
    # m[0]=1 for a real root; m[0]=2 for the two occupied endpoints.
    children = [[] for _ in range(m[0])]
    level = list(range(m[0]))
    for j, k in enumerate(m[1:], 1):
        cap = q + int(m[0] == 1 and j == 1)
        assert k <= cap * len(level)
        nxt = []
        for i in range(k):
            v = len(children)
            children[level[i // cap]].append(v)
            children.append([])
            nxt.append(v)
        level = nxt
    s = [None] * len(children)
    for i in reversed(range(len(s))):
        s[i] = tuple(sorted(s[v] for v in children[i]))
    return tuple(sorted(s[:m[0]]))

def complete(n, delta):
    G = nx.empty_graph(n)
    v = 1
    for p in range(n):
        for _ in range(delta if p == 0 else delta - 1):
            if v == n:
                return G
            G.add_edge(p, v)
            v += 1
    return G

@cache
def complete_code(n, delta):
    G = complete(n, delta)
    s = rooted_shapes(G)
    return min(s(v, None) for v in G)

def edge_check(q, a, b):
    pa, pb = profile(a), profile(b)
    m = tuple(map(sum, zip_longest(pa, pb, fillvalue=0)))
    largest = max(sum(pa), sum(pb))
    attainable = sum(min(q**j, x) for j, x in enumerate(m))
    return largest == attainable, tuple(sorted((a, b))) == prefix(q, m)

# Check the structural implication independently of any spectral comparison:
# even just top-wing equality, combined with all real-root prefixes, should
# leave precisely the complete tree in each (n,Delta) class.
grand = Counter()
for n in range(4, 17):
    counts = Counter()
    survivors = Counter()
    for G in nx.nonisomorphic_trees(n):
        delta = max(d for _, d in G.degree())
        if delta < 3:
            continue
        q = delta - 1
        counts["trees"] += 1
        s = rooted_shapes(G)
        if not all(prefix(q, profile(a)) == (a,)
                   for v in G for a in [s(v, None)]):
            continue
        counts["all_vertex_prefix"] += 1
        edges = [edge_check(q, s(u, v), s(v, u)) for u, v in G.edges()]
        top = all(t for t, _ in edges)
        full = all(f for _, f in edges)
        is_complete = min(s(v, None) for v in G) == complete_code(n, delta)
        assert top == full == is_complete, (n, delta, list(G.edges()), top, full)
        if top:
            counts["also_all_wing_equalities"] += 1
            survivors[delta] += 1
    assert survivors == Counter({d: 1 for d in range(3, n)})
    grand.update(counts)
    print("n", n, dict(counts))
print("total", dict(grand))

# Small explicit obstruction to dropping the midpoint requirement:
# a degree-three center with pendant arms of lengths 3,1,1.
T = nx.Graph([(0,1), (0,2), (0,3), (3,4), (4,5)])
P = nx.Graph([(0,1), (0,2), (0,3), (3,4), (1,5)])
C = complete(6, 3)
s, p = rooted_shapes(T), rooted_shapes(P)
assert all(prefix(2, profile(s(v, None))) == (s(v, None),) for v in T)
assert edge_check(2, s(0,3), s(3,0)) == (False, False)
m = tuple(map(sum, zip_longest(profile(s(0,3)), profile(s(3,0)), fillvalue=0)))
assert tuple(sorted((p(0,3), p(3,0)))) == prefix(2, m)
assert prefix(2, profile(p(0, None))) == (rooted_shapes(C)(0, None),)

intervals = []
for name, G in [('C', C), ('P', P), ('T', T)]:
    ds = dict(nx.all_pairs_shortest_path_length(G))
    D = S.Matrix(6, 6, lambda i,j: ds[int(i)][int(j)])
    x = D**6 * S.ones(6,1)
    ratios = [Fraction(int(a), int(b)) for a,b in zip(D*x, x)]
    intervals.append((min(ratios), max(ratios)))
    print(name, "W", sum(D)//2, "charpoly", S.factor(D.charpoly().as_expr()),
          "exact rho enclosure", intervals[-1])
assert intervals[0][1] < intervals[1][0] and intervals[1][1] < intervals[2][0]
```
