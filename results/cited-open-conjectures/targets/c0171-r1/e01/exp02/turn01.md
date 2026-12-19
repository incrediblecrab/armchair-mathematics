```python
from collections import Counter
from functools import cache, lru_cache
from fractions import Fraction
from itertools import permutations
from math import isqrt
import networkx as nx
import sympy as sp

# An expression is a sum of c/sqrt(p), stored as (p,c) pairs.
def pack(c):
    return tuple(sorted((p, k) for p, k in c.items() if k))

def sub(a, b):
    c = Counter(dict(a))
    c.subtract(dict(b))
    return pack(c)

@cache
def radical(p):
    q = max(i for i in range(1, isqrt(p) + 1) if p % (i*i) == 0)
    return q, p // (q*q)

@cache
def bounds(p, bits):
    s = 1 << bits
    h = isqrt(s*s // p)
    return h, h + (h*h*p != s*s)

@lru_cache(32768)
def sign(e):
    bits = 64
    while True:
        lo = hi = 0
        for p, k in e:
            a, b = bounds(p, bits)
            lo += k * (a if k > 0 else b)
            hi += k * (b if k > 0 else a)
        if lo > 0: return 1
        if hi < 0: return -1
        if lo == hi == 0: return 0
        if bits == 64:
            c = Counter()
            for p, k in e:
                q, r = radical(p)
                c[r] += Fraction(k, q*r)
            if not any(c.values()): return 0
        bits *= 2

def show(e):
    return str(sum((k/sp.sqrt(p) for p, k in e), sp.S.Zero))

@cache
def direction(shape):
    # Each edge here represents a pair of complementary edges.
    old, new = Counter({1: -1}), Counter({1: -2})
    for a, b in shape:
        old[a*b] += 2
        new[2*a] += 2
        new[2*b] += 2
    old, new = pack(old), pack(new)
    stretch = sign(sub(new, old)) < 0
    return (new if stretch else old), stretch

@lru_cache(8192)
def optimum(shapes):
    c = Counter()
    for shape in shapes:
        c.update(dict(direction(shape)[0]))
    return pack(c)

def verify(d, pi, t, e):
    mask = (1 << d) - 1
    order = tuple(range(d))
    edges = [set() for _ in range(d)]
    for _ in range(t):
        v = 0
        for i in order:
            w = v ^ (1 << i)
            edges[i].add((v, w))
            edges[i].add((w ^ mask, v ^ mask))
            v = w
        order = tuple(pi[i] for i in order)
    G = nx.Graph()
    G.add_edges_from(edge for group in edges for edge in group)
    neg = []
    for i, group in enumerate(edges):
        delta = Counter({1: -1})
        for u, v in group:
            a, b = G.degree(u), G.degree(v)
            delta[2*a] += 1
            delta[2*b] += 1
            delta[a*b] -= 1
        if sign(pack(delta)) < 0:
            neg.append((i, show(pack(delta))))
    for i, _ in neg:
        for u, v in edges[i]:
            G.remove_edge(u, v)
            G.add_edges_from([(u, (i,u,v)), ((i,u,v), v)])
    rad = nx.radius(G)
    products = Counter(G.degree(u)*G.degree(v) for u, v in G.edges())
    actual = products.copy()
    actual[1] -= rad
    assert nx.is_connected(G) and rad == d + len(neg) and sign(sub(pack(actual), e)) == 0
    return dict(pi_1based=tuple(i+1 for i in pi), t=t,
                negative_A_1based=[(i+1, a) for i,a in neg],
                n=len(G), m=G.number_of_edges(), rad=rad,
                degree_products=dict(sorted(products.items())), gap=show(e))

def run(d):
    identity = tuple(range(d))
    mask = (1 << d) - 1
    count = Counter()
    best = {}
    for pi in permutations(identity):
        order = identity
        E = [set() for _ in identity]
        deg = Counter()
        t = 0
        while True:
            t += 1
            v = 0
            for i in order:
                w = v ^ (1 << i)
                a, b = min(v, v^mask), min(w, w^mask)
                edge = (min(a,b), max(a,b))
                if edge not in E[i]:
                    E[i].add(edge)
                    deg[a] += 1
                    deg[b] += 1
                v = w
            shapes = tuple(sorted(tuple(sorted(
                (min(deg[a],deg[b]), max(deg[a],deg[b])) for a,b in group
            )) for group in E))
            e = optimum(shapes)
            s = sign(e)
            count[{-1:"negative", 0:"zero", 1:"positive"}[s]] += 1
            cycle = all(k == 2 for k in deg.values())
            count["cycles"] += cycle
            improves = any(direction(shape)[1] for shape in shapes)
            count["stretch_improves"] += improves
            if s < 0:
                print("COUNTEREXAMPLE", verify(d, pi, t, e), flush=True)
                return False
            for key, eligible in (("noncycle", not cycle), ("improved", improves)):
                if eligible and (key not in best or sign(sub(e, best[key][0])) < 0):
                    best[key] = (e, pi, t)
            order = tuple(pi[i] for i in order)
            if order == identity: break
    print("d =", d, dict(count), flush=True)
    for key, (e, pi, t) in best.items():
        print("minimum", key, verify(d, pi, t, e), flush=True)
    return True

for d in range(2, 8):
    if not run(d): break
```
