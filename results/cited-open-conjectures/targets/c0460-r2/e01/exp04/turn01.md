```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**18

@lru_cache(None)
def bounds(q):
    a = isqrt(S*S // q)
    return a, a + int(a*a*q != S*S)

def template(k, roots, lengths):
    g = nx.cycle_graph(k)
    tails = []
    for r, t in zip(roots, lengths):
        path = list(range(len(g), len(g) + t))
        nx.add_path(g, [r] + path)
        tails.append(path)
    return g, tails

def histogram(g, b):
    D = [sum(b[y] for y in g[x]) for x in g]
    h = Counter()
    for x, y in g.edges:
        h[D[x]*D[y]] += b[x]*b[y]
    return h

def radical(h):
    return sum(c/sp.sqrt(q) for q, c in h.items())

def sign(h):
    lo = hi = 0
    for q, c in h.items():
        a, b = bounds(q)
        lo += c*(a if c >= 0 else b)
        hi += c*(b if c >= 0 else a)
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    return int(sp.sign(sp.simplify(radical(h))))

def scan(name, g, assignments):
    r = nx.radius(g)
    assert r >= 2  # Within-bag distance 2 cannot increase this radius.
    best = [1]*len(g)
    hbest = histogram(g, best)
    n = ties = 0
    for b in assignments:
        h = histogram(g, b)
        h.subtract(hbest)
        cmp = sign(h)
        n += 1
        if cmp < 0:
            best, hbest, ties = list(b), histogram(g, b), 1
        elif cmp == 0:
            ties += 1
    print(name, "assignments", n, "rad", r, "min margin",
          sp.simplify(radical(hbest) - r + 1), "minimizers", ties,
          "nonunit bags", [(i,v) for i,v in enumerate(best) if v != 1],
          "degree-product histogram", sorted(hbest.items()))

def sparse(n):
    yield [1]*n
    for j in (1, 2):
        for sites in combinations(range(n), j):
            for vals in product((2, 3, 8, 64, 1024), repeat=j):
                b = [1]*n
                for i, v in zip(sites, vals):
                    b[i] = v
                yield b

g, _ = template(6, (0,2,4), (3,3,3))
scan("s=1,t=3 binary exhaustive", g, product((1,2), repeat=len(g)))

for k, roots, ts in [(12,(0,4,8),(4,4,4)), (13,(0,3,9),(1,4,6))]:
    g, _ = template(k, roots, ts)
    scan(("sparse", k, roots, ts), g, sparse(len(g)))

s, t = 6, 12
g, tails = template(6*s, (0,2*s,4*s), (t,t,t))
words = list(product((1,2,7), repeat=3))
def periodic():
    for arc, tail, junction in product(words, words, (1,3,11)):
        b = [1]*len(g)
        for j, path in enumerate(tails):
            root = 2*s*j
            b[root] = junction
            for i in range(1, 2*s):
                b[root+i] = arc[(i-1)%3]
            for i, x in enumerate(path):
                b[x] = tail[i%3]
        yield b
scan("independent period-3 arc and tail words", g, periodic())

# An inserted period away from junctions/tips costs exactly this radical sum.
# Compare twice that cost to the period length, with certified signs.
for p in range(1, 8):
    counts = Counter()
    for w in product((1,2,7,64), repeat=p):
        d = [w[(i-1)%p] + w[(i+1)%p] for i in range(p)]
        h = Counter({1: -p})
        for i in range(p):
            j = (i+1)%p
            h[d[i]*d[j]] += 2*w[i]*w[j]
        counts[sign(h)] += 1
    print("period", p, "cost vs p/2:", dict(sorted(counts.items())))
```
