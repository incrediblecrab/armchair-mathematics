```python
from collections import Counter
from fractions import Fraction
from functools import cache
import networkx as nx

def rooted_data(adj, root):
    widths = Counter()
    def visit(v, parent, depth):
        widths[depth] += 1
        return tuple(sorted(visit(w, v, depth+1) for w in adj[v] if w != parent))
    key = visit(root, -1, 0)
    return key, tuple(widths[j] for j in range(len(widths)))

@cache
def prefix(profile, delta):
    adj = [[] for _ in range(sum(profile))]
    start, nxt = 0, 1
    for j, width in enumerate(profile[1:]):
        cap = delta if j == 0 else delta-1
        for i in range(width):
            p, v = start + i//cap, nxt+i
            adj[p].append(v)
            adj[v].append(p)
        start, nxt = nxt, nxt+width
    return adj

@cache
def bounds(key, k):
    parent = [-1]
    def add(children, p):
        for subtree in children:
            v = len(parent)
            parent.append(p)
            add(subtree, v)
    add(key, 0)
    n = len(parent)
    def mul(x):
        s = x[:]
        for v in range(n-1, 0, -1):
            s[parent[v]] += s[v]
        y = [sum(s[1:])] + [0]*(n-1)
        for v in range(1, n):
            y[v] = y[parent[v]] + s[0] - 2*s[v]
        return y
    x = [1]*n
    for _ in range(k):
        x = mul(x)
    r = list(map(Fraction, mul(x), x))
    return min(r), max(r)

# Check the equality case independently: compare rooted, not unrooted,
# isomorphism. Include every maximum-degree rooting up to rooted isomorphism.
seen, counts, powers, issue = set(), Counter(), Counter(), []
for G in nx.nonisomorphic_trees(14):
    d = max(dict(G.degree()).values())
    if d not in (3, 4):
        continue
    for v in G:
        if G.degree(v) != d:
            continue
        key, m = rooted_data(G.adj, v)
        if key in seen:
            continue
        seen.add(key)
        pk, check = rooted_data(prefix(m, d), 0)
        assert check == m
        internal_hole = any(m[j] < d*(d-1)**(j-1) for j in range(1,len(m)-1))
        if pk == key:
            counts[d, internal_hole, "rooted prefix"] += 1
            continue
        for k in (1, 2, 4, 8, 16, 32, 64):
            lo, hi = bounds(key, k)
            pl, pu = bounds(pk, k)
            if lo > pu:
                counts[d, internal_hole, "strictly above"] += 1
                powers[k] += 1
                break
            if hi < pl:
                issue.append(("below prefix", d, m, key, hi, pl))
                break
        else:
            issue.append(("overlap", d, m, key))
print("Order 14 distinct rooted classes:", len(seen))
print("Counts (maximum degree, hole above last level, comparison):", sorted(counts.items()))
print("First separating powers:", sorted(powers.items()), "exceptions:", issue[:3])

# Independently recover the rational separation for the closest surviving
# prefix class at order 77 directly from shortest-path distance matrices.
for m in ((1,4,12,36,24), (1,4,11,9,25,27)):
    adj = prefix(m, 4)
    G = nx.Graph({v: a for v,a in enumerate(adj)})
    D = [list(dict(sorted(nx.single_source_shortest_path_length(G,v).items())).values())
         for v in range(len(adj))]
    x = [1]*len(adj)
    for k in range(4):
        y = [sum(a*b for a,b in zip(row,x)) for row in D]
        if k == 3:
            r = list(map(Fraction, y, x))
            print("Profile", m, "W", sum(map(sum, D))//2,
                  "direct L3, U3", str(min(r)), str(max(r)))
        x = y
```
