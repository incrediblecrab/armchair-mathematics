```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import json
import tempfile
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="cut312-", dir=".")).resolve()
print("WORK", work, flush=True)

# Colors 0,1 are ordinary P heads and Q tails; 2,3 are the R head and tail.
profiles = [(0,p,12-p,l,h) for p in (4,5,6)
            for l in range(3,12-(12-p))
            for h in range(12-p+l,12)] + [(1,5,6,2,12)]
assert len(profiles) == 11

def treecode(g, centers, colors):
    def rooted(u, parent):
        return colors[u], tuple(sorted(rooted(v,u) for v in g[u] if v != parent))
    return min(rooted(c,None) for c in centers)

@cache
def aut(t):
    return prod(aut(k)**m * factorial(m) for k,m in Counter(t[1]).items())

@cache
def sizes(t):
    a = int(t[0] % 2 == 0)
    b = 1-a
    for ch in t[1]:
        i,j = sizes(ch)
        a += i
        b += j
    return a,b

catalog = defaultdict(set)
marked = set()
for n in range(1,14):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for g in trees:
        centers = nx.center(g)
        bip = nx.algorithms.bipartite.color(g)
        for flip in range(2):
            c = {v: (bip[v]^flip) for v in g}
            a = sum(x == 0 for x in c.values())
            b = n-a
            if n <= 12 and a <= 6 and b <= 8:
                catalog[a,b].add(treecode(g,centers,c))
            if (a,b) == (6,7):
                for i,j in product([v for v in g if c[v]==0],
                                   [v for v in g if c[v]==1]):
                    if g.has_edge(i,j):
                        continue
                    c[i], c[j] = 2,3
                    marked.add(treecode(g,centers,c))
                    c[i], c[j] = 0,1

@cache
def collections(a,b,k):
    if k == 0:
        return ((),) if (a,b) == (0,0) else ()
    if a+b < k:
        return ()
    result = set()
    for (i,j), types in catalog.items():
        if i>a or j>b or a+b-i-j < k-1:
            continue
        for rem in collections(a-i,b-j,k-1):
            for t in types:
                if not rem or t <= rem[0]:
                    result.add((t,)+rem)
    return tuple(sorted(result))

# Independent labeled count by the component containing one specified head.
@cache
def labeled(a,b,k):
    if a == 0:
        return int(b == k)
    if k == 0 or a+b < k:
        return 0
    z = 0
    for i in range(1,a+1):
        for j in range(b+1):
            count = i**(j-1)*j**(i-1) if j else int(i == 1)
            z += comb(a-1,i-1)*comb(b,j)*count*labeled(a-i,b-j,k-1)
    return z

def emit(forest,r,p,q,h):
    ids = [iter(range(p)), iter(range(p,p+q)), iter([11]), iter([11])]
    adj = [0]*12
    def visit(t):
        c,children = t
        u = next(ids[c])
        for child in children:
            v = visit(child)
            i,j = (u,v) if c%2 else (v,u)
            assert i!=j and not (adj[i] >> j & 1)
            adj[i] |= 1<<j
        return u
    for t in forest:
        visit(t)
    # Opposite colors of adjacent centers prevent a center-exchanging automorphism.
    stabilizer = prod(aut(t)**m * factorial(m) for t,m in Counter(forest).items())
    weight, rem = divmod(factorial(p)*factorial(q),stabilizer)
    assert rem == 0 and sum(x.bit_count() for x in adj) == h
    return [adj[p:],weight]

summary = {}
for r,p,q,h in sorted({(r,p,q,h) for r,p,q,l,h in profiles}):
    F = ((t,) for t in sorted(marked)) if r else collections(p,q,12-h)
    key = f"{r}-{p}-{q}-{h}"
    orbit_weights = {}
    with (work/(key+".jsonl")).open("x") as f:
        for forest in F:
            rows,weight = emit(forest,r,p,q,h)
            rows = tuple(rows)
            assert rows not in orbit_weights
            orbit_weights[rows] = weight
            print(json.dumps([rows,weight],separators=(",",":")),file=f)
    a,b = p+r,q+r
    expected = labeled(a,b,a+b-h)
    if r:
        # In a uniformly labeled tree of K_{a,b} a specified edge occurs
        # with probability h/(ab). Here that edge would be an R-loop.
        expected,rem = divmod(expected*(a*b-h),a*b)
        assert not rem
    got = sum(orbit_weights.values())
    assert got == expected, (key,got,expected)
    summary[key] = [len(orbit_weights),got]
    print(key,"orbits/labeled",*summary[key],flush=True)

(work/"profiles.json").write_text(json.dumps(profiles))
(work/"orbits.json").write_text(json.dumps(summary))
print("profile-weighted totals",
      [sum(summary[f"{r}-{p}-{q}-{h}"][i] for r,p,q,l,h in profiles) for i in (0,1)])
```
