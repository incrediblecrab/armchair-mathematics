```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations
from math import isqrt, gcd
import sympy as sp

# Repeat a permutation block on k disjoint consecutive coordinate intervals.
# For k >= 2 the graph consists of 2k copies of the monotone block, cyclically
# joined at their poles. Every junction has degree deg(start) + deg(end).
# Thus 1+R-D = 1+k*A exactly. A negative A would amplify to a counterexample.
def signature(c):
    return tuple(sorted((q, n) for q, n in c.items() if n))

@cache
def floor_invroot(q, bits):
    return isqrt((1 << (2*bits)) // q)

@cache
def sign(t):
    bits = 64
    while True:
        mid = sum(n*(2*floor_invroot(q, bits)+1) for q, n in t)
        if abs(mid) > sum(abs(n) for q, n in t):
            return 1 if mid > 0 else -1
        if bits == 64:
            c = Counter()
            for q, n in t:
                a = max(j for j in range(1, isqrt(q)+1) if q % (j*j) == 0)
                c[q//(a*a)] += Fraction(n, a)
            if not any(c.values()):
                return 0
        bits *= 2

@cache
def cmp(t, u):
    c = Counter(dict(t))
    c.subtract(dict(u))
    return sign(signature(c))

@cache
def coord(types):
    c = Counter({1: -1})
    delta = Counter({1: -1})
    for a, b in types:
        c[a*b] += 2
        delta[a*b] -= 2
        delta[2*a] += 2
        delta[2*b] += 2
    improve = sign(signature(delta)) < 0
    if improve:
        c.update(delta)
    return signature(c), improve

def expr(t):
    return sum((n/sp.sqrt(q) for q, n in t), sp.Integer(0))

best = {}
counts = Counter()
def record(label, t, detail):
    if label not in best or cmp(t, best[label][0]) < 0:
        best[label] = (t, detail)

def examine(p, cap=None):
    h = len(p)
    full = (1 << h)-1
    ident = tuple(range(h))
    order = ident
    edges = [set() for _ in p]
    deg = Counter()
    s = 0
    while True:
        s += 1
        x = 0
        for i in order:
            y = x | (1 << i)
            if x not in edges[i]:
                edges[i].add(x)
                deg[x] += 1
                deg[y] += 1
            x = y
        seam = deg[0] + deg[full]
        def degree(x):
            return seam if x == 0 or x == full else deg[x]
        A, doubled = Counter(), []
        for i, lows in enumerate(edges):
            bit = 1 << i
            types = tuple(sorted(tuple(sorted((degree(x), degree(x|bit)))) for x in lows))
            c, improve = coord(types)
            A.update(dict(c))
            if improve:
                doubled.append(i+1)
        t = signature(A)
        detail = (h, tuple(i+1 for i in p), s, tuple(doubled), seam)
        counts[sign(t)] += 1
        record("all blocks", t, detail)
        if any(len(e) > 1 for e in edges):
            record("branching blocks", t, detail)
        if doubled:
            record("at least one strict doubling", t, detail)
        if len(doubled) >= 2:
            record("at least two strict doublings", t, detail)
        if seam >= 10:
            record("junction degree >= 10", t, detail)
        if sign(t) < 0:
            k = 2
            while True:
                margin = Counter({q: k*n for q, n in t})
                margin[1] += 1
                if sign(signature(margin)) < 0:
                    print("COUNTEREXAMPLE block detail =", detail, "k =", k,
                          "d =", k*h, "margin =", expr(signature(margin)), flush=True)
                    raise SystemExit
                k *= 2
        order = tuple(p[i] for i in order)
        if order == ident or (cap is not None and s >= cap):
            return

for h in range(2, 8):
    for p in permutations(range(h)):
        examine(p)
for p in permutations(range(8)):
    examine(p, 2)

# Larger blocks: many independent improvements, and high-degree junctions.
for b in (3, 5, 10, 25, 50):
    p = tuple(j for a in range(0, 3*b, 3) for j in (a, a+2, a+1))
    examine(p)
    print("spaced swaps:", b, "triples (fixed, swapped, swapped)", flush=True)
for h in (9, 12, 16, 24, 32):
    for t in range(1, h):
        if gcd(t, h) == 1:
            examine(tuple((i+t) % h for i in range(h)))

print("exact slope signs (parameter cases, not isomorphism classes):", dict(counts))
for label, (t, detail) in best.items():
    print(label, "A =", expr(t), "(block width, pi one-line, s, doubled, junction degree) =", detail)
```
