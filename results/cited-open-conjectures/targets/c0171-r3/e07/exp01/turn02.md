```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import networkx as nx
import numpy as np

cert = Path("/tmp/randic_cert_pr4di89x")
tables = {}
for K in (1, 2, 3):
    with np.load(cert / f"k{K}.npz", allow_pickle=False) as z:
        tables[K] = {s: z[s] for s in ("I", "T", "W", "E", "prefix", "r1", "r2", "r3", "r4")}

def exported_word_score(w):
    r = len(w)-1
    k = sum(w)-2*r
    z = tables[min(3, k)]
    ix = [None] + [bisect_right(z["T" if j == r else "I"], w[j])-1
                   for j in range(1, r+1)]
    assert min(ix[1:]) >= 0
    if r < 5:
        return int(z[f"r{r}"][tuple(ix[1:])])
    # Track multiplicities explicitly, including the just-touching r=5 case.
    covered = [0, 1, 2]
    s = int(z["prefix"][tuple(ix[1:5])])
    for j in range(3, r-2):
        s += int(z["W"][tuple(ix[j-2:j+3])])
        covered.append(j)
    s += int(z["E"][tuple(ix[-5:])])
    covered.extend([r-2, r-1, r])
    assert covered == list(range(r+1))
    return s

M = 10**18
@lru_cache(None)
def edge_q_upper(d, h):
    # Rational upper enclosure directly from the definition, independent of G.
    assert 1 <= d < h
    t = isqrt(d*h)
    inv = F(1, t) if t*t == d*h else F(isqrt(M*M//(d*h)), M)
    assert inv*inv*d*h <= 1
    return F(1, d) + F(1, h) - 2*inv

by_radius, by_budget = Counter(), Counter()
smallest_slack = {}
def audit_center(g, c, r, deg):
    dist = nx.single_source_shortest_path_length(g, c)
    assert max(dist.values()) == r
    w = tuple(Counter(dist.values())[j] for j in range(r+1))
    k = len(g)-2*r
    assert w[0] == 1 and w[-1] >= 1 and all(a >= 2 for a in w[1:-1])
    assert k == (w[-1]-1) + sum(a-2 for a in w[1:-1])
    assert max(deg.values()) <= k+2

    charged = [Counter() for _ in w]
    forward = Counter()
    senders = [set() for _ in w]
    for u, v in g.edges():
        i, j = dist[u], dist[v]
        assert abs(i-j) <= 1
        if i == j:
            assert not (2 <= i <= r-2 and w[i] == 2)
        else:
            p, child = (u, v) if i < j else (v, u)
            forward[p] += 1
            senders[dist[p]].add(p)
        d, h = deg[u], deg[v]
        if d != h:
            a, b = (u, v) if d < h else (v, u)
            charged[dist[a]][deg[a], deg[b]] += 1
    for v in g:
        i = dist[v]
        if 1 <= i < r-1:
            assert forward[v] < w[i+1]
    for i in range(1, r):
        assert len(senders[i]) >= (2 if i+1 < r else 1)

    q = [sum((m*edge_q_upper(d,h) for (d,h),m in layer.items()), F(0))
         for layer in charged]
    score = exported_word_score(w)
    slack = score - 6000*(sum(q)-k)
    assert slack >= 0, (c, w, score, slack)
    big = [i for i in range(1, r+1) if w[i] >= 1025]
    if big:
        assert sum(w[i]-q[i] for i in big) > 23*len(big)
    by_radius[r] += 1
    by_budget[min(k,3)] += 1
    key = min(r,5)
    if key not in smallest_slack or slack < smallest_slack[key][0]:
        smallest_slack[key] = (slack, w)
    return w, q, charged

def audit_all_centers(g):
    ecc = nx.eccentricity(g)
    r = min(ecc.values())
    if len(g) == 2*r:
        return
    deg = dict(g.degree())
    for c, e in ecc.items():
        if e == r:
            audit_center(g, c, r, deg)

for g in nx.graph_atlas_g():
    if len(g) >= 2 and nx.is_connected(g):
        audit_all_centers(g)
for n in range(8, 15):
    for g in nx.nonisomorphic_trees(n):
        audit_all_centers(g)
for n in range(10, 25):
    for j in range(2, n//2+1):
        g = nx.cycle_graph(n)
        g.add_edge(0, j)
        g.add_edge(n//2, n)
        audit_all_centers(g)

# A genuine centered graph where subtracting 23 in EACH big layer is false.
# Layer 1 has 126^2 vertices. Vertex 1 is adjacent to every other vertex
# there except vertex 2. All 1025 terminal leaves attach only to vertex 1.
a, b = 126**2, 1025
g = nx.Graph()
g.add_edges_from((0,j) for j in range(1,a+1))
g.add_edges_from((1,j) for j in range(3,a+1))
g.add_edges_from((1,j) for j in range(a+1,a+b+1))
deg = dict(g.degree())
assert deg[1] == 130**2 and max(deg.values()) < len(g)-1
assert nx.eccentricity(g, 0) == 2  # no universal vertex, hence 0 is a center
w, q, charged = audit_center(g, 0, 2, deg)
assert charged[-1] == {(1,130**2): b}
terminal_saving = b*(1 - (1-F(1,130))**2)
assert b-q[-1] == terminal_saving < 23
aggregate_saving_lower = sum(w[i]-q[i] for i in (1,2))
assert aggregate_saving_lower > 46

print("Graph-to-exported-score checks by radius:", sorted(by_radius.items()))
print("Checks by budget 1, 2, >=3:", sorted(by_budget.items()))
print("Least certified slack in scaled units, rounded DOWN; example widths:")
for key, (s, w) in sorted(smallest_slack.items()):
    print(key if key < 5 else ">=5", s.numerator//s.denominator, w)
print("Aggregate stress graph: widths", w if False else (1,a,b),
      "exact terminal saving", terminal_saving,
      "aggregate saving strictly above", aggregate_saving_lower.numerator//aggregate_saving_lower.denominator,
      "required aggregate saving", 46)
```
