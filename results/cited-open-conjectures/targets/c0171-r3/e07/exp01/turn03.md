```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import inf, isqrt
import networkx as nx

# Standalone audit: no files from an earlier sandbox are needed.
S = 6000
bands = [(j, j) for j in range(1, 11)] + [(11, 16)] + [
    (2**j + 1, 2**(j+1)) for j in range(4, 10)
] + [(1025, inf)]

@lru_cache(None)
def band(w):
    return next((lo, hi) for lo, hi in bands if lo <= w <= hi)

@lru_cache(None)
def G(d, h):
    if h <= d:
        return 0
    if h == inf:
        return 1000
    # Least integer g >= 1000*(1-sqrt(d/h))^2, by squared comparisons.
    lo, hi = -1, 1000
    while hi-lo > 1:
        g = (lo+hi)//2
        a = 1000*(h+d)-h*g
        if a <= 0 or a*a <= 4_000_000*d*h:
            hi = g
        else:
            lo = g
    return hi

@lru_cache(None)
def literal_scores(w):
    # All indices refer to the full word, even when both boundaries are close.
    r, k = len(w)-1, sum(w)-2*(len(w)-1)
    D = k+2 if k <= 2 else inf
    low, high = zip(*(band(a) for a in w))
    quotas = [(0, 0, high[1])]
    for i in range(1, r+1):
        p = high[i-1] - int(i >= 2 and i < r and w[i] == 2)
        m = 0 if 2 <= i <= r-2 and w[i] == 2 else high[i]-1
        f = high[i+1]-int(i+1 < r) if i < r else 0
        quotas.append((p, m, f))
    H = [min(D, sum(t)) for t in quotas]
    scores = [6*G(low[1], H[1])]
    for i in range(1, r+1):
        base = 1 if i == r else 2
        if low[i] == 1025:
            scores.append(S*(base-23))
            continue
        p, m, f = quotas[i]
        caps = (H[i-1], H[i], H[i+1] if i < r else 0)
        h = max(a for a, available in zip(caps, quotas[i]) if available)
        free = sender = 6*G(4, h) if H[i] >= 4 else -S
        for d in (1, 2, 3):
            if d > H[i]:
                continue
            for parents in range(1, d+1):
                for inside in range(d-parents+1):
                    children = d-parents-inside
                    if parents > p or inside > m or children > f:
                        continue
                    v = (6//d)*sum(a*G(d,b) for a,b in
                                   zip((parents, inside, children), caps))
                    free = max(free, v)
                    if children:
                        sender = max(sender, v)
        ns = 2 if i+1 < r else int(i < r)
        scores.append(S*base + low[i]*(free-S) + ns*(sender-free))
    return scores, quotas

M = 10**20
@lru_cache(None)
def edge_upper(d, h):
    assert d < h
    t = isqrt(d*h)
    inv = F(1,t) if t*t == d*h else F(isqrt(M*M//(d*h)),M)
    assert inv*inv*d*h <= 1
    return F(1,d)+F(1,h)-2*inv

by_r, by_k = Counter(), Counter()
least = {}
def audit(g, c, r, deg):
    dist = nx.single_source_shortest_path_length(g, c)
    counts = Counter(dist.values())
    w = tuple(counts[i] for i in range(r+1))
    k = len(g)-2*r
    assert max(dist.values()) == r and w[0] == 1
    assert all(v >= 2 for v in w[1:-1]) and w[-1] >= 1
    assert k == sum(v-2 for v in w[1:-1])+w[-1]-1
    assert max(deg.values()) <= k+2

    scores, quotas = literal_scores(w)
    charged = [Counter() for _ in w]
    senders = Counter()
    for u in g:
        i = dist[u]
        actual = [0,0,0]
        for v in g[u]:
            offset = dist[v]-i
            assert abs(offset) <= 1
            actual[offset+1] += 1
            if deg[u] < deg[v]:
                charged[i][deg[u],deg[v]] += 1
        assert not i or actual[0] >= 1
        assert all(a <= b for a,b in zip(actual,quotas[i])), (w,i,u,actual,quotas[i])
        if actual[2]:
            senders[i] += 1
    for i in range(1,r):
        assert senders[i] >= (2 if i+1 < r else 1)

    q = [sum((m*edge_upper(d,h) for (d,h),m in row.items()),F(0))
         for row in charged]
    slack = []
    big = []
    for i, qi in enumerate(q):
        extra = 0 if i == 0 else w[i]-(1 if i == r else 2)
        slack.append(scores[i]-S*(qi-extra))
        if w[i] >= 1025:
            big.append(i)
        else:
            assert slack[-1] >= 0, ("individual domination",w,i,slack[-1])
    if big:
        assert sum(slack[i] for i in big) > 0, ("aggregate domination",w)
    assert sum(slack) == sum(scores)-S*(sum(q)-k)
    assert sum(scores) <= 0, ("positive relaxed word; not yet a graph violation",w,sum(scores))
    by_r[r] += 1
    by_k[min(3,k)] += 1
    key = min(5,r)
    if key not in least or sum(slack) < least[key][0]:
        least[key] = (sum(slack),w)
    return w, q, charged

def all_centers(g):
    ecc = nx.eccentricity(g)
    r = min(ecc.values())
    assert len(g) >= 2*r
    if len(g) > 2*r:
        deg = dict(g.degree())
        for c in g:
            if ecc[c] == r:
                audit(g,c,r,deg)

for g in nx.graph_atlas_g():
    if len(g) >= 2 and nx.is_connected(g):
        all_centers(g)
for n in range(8,15):
    for g in nx.nonisomorphic_trees(n):
        all_centers(g)
for n in range(10,25):
    for j in range(2,n//2+1):
        g = nx.cycle_graph(n)
        g.add_edges_from([(0,j),(n//2,n)])
        all_centers(g)

# Real graph testing the distinction between individual and aggregate savings.
a,b = 126**2,1025
g = nx.Graph()
g.add_edges_from((0,j) for j in range(1,a+1))
g.add_edges_from((1,j) for j in range(3,a+1))
g.add_edges_from((1,j) for j in range(a+1,a+b+1))
deg = dict(g.degree())
assert deg[1] == 130**2 and max(deg.values()) < len(g)-1
assert nx.eccentricity(g,0) == 2  # no universal vertex, so 0 is a center
w,q,charged = audit(g,0,2,deg)
assert charged[-1] == {(1,130**2): b}
saving = b*(1-(1-F(1,130))**2)
assert b-q[-1] == saving < 23
aggregate = a+b-q[1]-q[2]
assert aggregate > 46

print("Center checks by radius:", sorted(by_r.items()))
print("Center checks by k=1,2,>=3:", sorted(by_k.items()))
print("Distinct exact width words:", literal_scores.cache_info().currsize)
print("Least certified slack, rounded down in scaled units, with witness widths:")
for key,(s,word) in sorted(least.items()):
    print(key if key < 5 else ">=5", s.numerator//s.denominator, word)
print("Stress graph:", w, "exact terminal saving:", saving,
      "aggregate saving at least:", aggregate.numerator//aggregate.denominator,
      "required:", 46)
```
