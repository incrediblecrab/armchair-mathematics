```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import isqrt
import networkx as nx
import sympy as sp

# A sparse expression represents sum_k c[k]/sqrt(k), including k=1.
def key(c):
    return tuple(sorted((k, v) for k, v in c.items() if v))

def diff(a, b):
    c = Counter(dict(a))
    c.subtract(dict(b))
    return key(c)

@lru_cache(None)
def floor_unit(k, scale):
    return isqrt(scale * scale // k)

@lru_cache(None)
def sign(expr):
    if not expr:
        return 0
    scale = 10**24
    error = sum(abs(c) for k, c in expr)
    while True:
        approx = sum(c * floor_unit(k, scale) for k, c in expr)
        if abs(approx) > error:
            return 1 if approx > 0 else -1
        if scale == 10**24:
            coeff = Counter()
            for k, c in expr:
                t = max(j for j in range(1, isqrt(k) + 1) if k % (j*j) == 0)
                s = k // (t*t)
                coeff[s] += Fraction(c, t*s)
            if not any(coeff.values()):
                return 0
        scale *= scale

@lru_cache(None)
def optimize_direction(pairs):
    assert len(pairs) >= 2
    one, two = Counter({1: -1}), Counter({1: -2})
    for a, b in pairs:
        one[a*b] += 1
        two[2*a] += 1
        two[2*b] += 1
    one, two = key(one), key(two)
    return (2, two) if sign(diff(two, one)) < 0 else (1, one)

def core(p):
    d = len(p)
    full = (1 << d) - 1
    vertices = {0, full}
    for order in (range(d), p):
        x = 0
        for i in order:
            x |= 1 << i
            vertices.update((x, full ^ x))
    directions = [[] for _ in range(d)]
    deg = Counter()
    for x in vertices:
        bits = x
        while bits:
            bit = bits & -bits
            bits ^= bit
            y = x ^ bit
            if y in vertices:
                directions[bit.bit_length()-1].append((y, x))
                deg[y] += 1
                deg[x] += 1
    return directions, deg

def optimize(directions, deg):
    total, lengths = Counter(), []
    for edges in directions:
        pairs = tuple(sorted(tuple(sorted((deg[x], deg[y]))) for x, y in edges))
        length, contribution = optimize_direction(pairs)
        lengths.append(length)
        total.update(dict(contribution))
    return key(total), tuple(lengths)

def symbolic(expr):
    return sum((sp.Integer(c)/sp.sqrt(k) for k, c in expr), sp.S.Zero)

def verify(p, lengths, gap):
    directions, _ = core(p)
    G = nx.Graph()
    fresh = 1 << len(p)
    for length, edges in zip(lengths, directions):
        for x, y in edges:
            if length == 1:
                G.add_edge(x, y)
            else:
                G.add_edges_from(((x, fresh), (fresh, y)))
                fresh += 1
    rad = nx.radius(G)
    actual = Counter(G.degree(x)*G.degree(y) for x, y in G.edges)
    actual[1] -= rad
    assert rad == sum(lengths) and sign(diff(key(actual), gap)) == 0
    return (len(G), G.number_of_edges(), rad)

for d in range(2, 9):
    stats = Counter()
    best = None
    for p in permutations(range(d)):
        if p > p[::-1]:  # reversing a chain gives its complements
            continue
        directions, deg = core(p)
        gap, lengths = optimize(directions, deg)
        s = sign(gap)
        stats["tested"] += 1
        stats[("negative", "zero", "positive")[s+1]] += 1
        stats["strict_stretch_gain"] += (2 in lengths)
        if max(deg.values()) > 2:
            stats["noncycle"] += 1
            if best is None or sign(diff(gap, best[0])) < 0:
                best = (gap, p, lengths)
    print("d =", d, dict(stats), flush=True)
    if best:
        gap, p, lengths = best
        print("  least noncycle gap:", symbolic(gap), "second permutation:", p,
              "lengths:", lengths, "verified (n,m,rad):", verify(p, lengths, gap),
              flush=True)
```
