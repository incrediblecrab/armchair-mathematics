```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
from random import Random
import sympy as sp

# Stronger test of the witness hypothesis: delete both members of a
# farthest pair. Every remaining vertex then retains its own witness.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def last_layer(g, x, live):
    front = seen = 1 << x
    d = 0
    while True:
        near = 0
        for u in bits(front):
            near |= g[u]
        near &= live & ~seen
        if not near:
            return (d, front) if seen == live else (-1, 0)
        seen |= near
        front = near
        d += 1

def paired_radius(g, mate):
    live = (1 << len(g)) - 1
    r = None
    for v, w in enumerate(mate):
        d, layer = last_layer(g, v, live)
        if layer != 1 << w or (r is not None and d != r):
            return 0
        r = d
    return r

def types(g, live):
    deg = [(a & live).bit_count() for a in g]
    return Counter(tuple(sorted((deg[i], deg[j]))) for i in bits(live)
                   for j in bits((g[i] & live) >> (i+1))
                   for j in (j+i+1,))

B = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(B*B // q)

def radical(C):
    return sum(c/sp.sqrt(a*b) for (a,b), c in C.items())

def sign(C, integer=0):
    lo = hi = integer*B
    for (a,b), c in C.items():
        z = c*unit(a*b)
        lo += z + min(c, 0)
        hi += z + max(c, 0)
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(radical(C) + integer)))

stats = Counter()
best = {}
example = {}
def test(g, mate, tag):
    r = paired_radius(g, mate)
    if r < 3:
        return
    n = len(g)
    h = n//2
    live = (1 << n)-1
    ds = [a.bit_count() for a in g]
    C = types(g, live)
    assert sum(C.values())*2 == sum(ds)
    auto = all((g[mate[u]] >> mate[v]) & 1
               for u in range(n) for v in bits(g[u]))
    irr = min(ds) < max(ds)
    stats[tag, "paired"] += 1
    stats[tag, "irregular"] += int(irr)
    stats[tag, "nonautomorphic"] += int(not auto)
    if irr:
        key = tag
        if key not in best:
            improve = True
        else:
            old_r, old_C = best[key]
            diff = C.copy()
            diff.subtract(old_C)
            improve = sign(diff, old_r-r) < 0
        if improve:
            best[key] = (r, C)
    if not auto and (not example or n < example["n"]):
        example.update(n=n, r=r, mate=mate, C=C,
                       edges=[(u,v) for u in range(n) for v in bits(g[u]) if u<v])
    assert sign(C, -r) >= 0
    # If some opposite pair separates G, the two components should
    # each be a simple geodesic: the only possibility is an even cycle.
    # Otherwise test sum_A R(G-A) <= (h-1) R(G) exactly.
    difference = Counter({k:(h-1)*v for k,v in C.items()})
    sep = 0
    for x, y in enumerate(mate):
        if x > y:
            continue
        rem = live ^ (1 << x) ^ (1 << y)
        if last_layer(g, next(bits(rem)), rem)[0] < 0:
            sep += 1
            continue
        assert all(last_layer(g, u, rem)[0] >= r for u in bits(rem))
        difference.subtract(types(g, rem))
    if sep:
        assert set(ds) == {2} and n == 2*r and sep == h
        stats[tag, "cycles"] += 1
    else:
        assert sign(difference) >= 0
        stats[tag, "connected pair deletions"] += h

def pair_options(i,j):
    a,b,c,d = 2*i,2*i+1,2*j,2*j+1
    return ((), ((a,c),), ((a,d),), ((b,c),), ((b,d),),
            ((a,c),(b,d)), ((a,d),(b,c)))

def graph(n, edges):
    g = [0]*n
    for u,v in edges:
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)

# Complete for orders 6 and 8 with prescribed opposite pairs, up to
# relabeling to put the pairs in this order. Distance >=3 forces the
# edges between any two pair-blocks to be a partial matching, but
# permitting the four singleton states does NOT impose an automorphism.
for h in (3,4):
    opts = [pair_options(i,j) for i,j in combinations(range(h),2)]
    tag = f"all fixed-pair encodings n={2*h}"
    mate = tuple(u^1 for u in range(2*h))
    for states in product(*opts):
        g = graph(2*h, (e for state in states for e in state))
        if min(a.bit_count() for a in g) >= 2:
            test(g, mate, tag)
    print(tag, "encodings", 7**len(opts))

rng = Random(934011)
for h in (5,6,8,12):
    opts = [pair_options(i,j) for i,j in combinations(range(h),2)]
    mate = tuple(u^1 for u in range(2*h))
    tag = f"sample n={2*h}"
    for trial in range(400):
        g = graph(2*h, (e for o in opts for e in o[rng.choice(
            (0,1,2,3,4,5,5,5,5,6,6,6,6))]))
        test(g, mate, tag)

for r in range(3,25):
    g = graph(2*r, ((i,(i+1)%(2*r)) for i in range(2*r)))
    test(g, tuple((i+r)%(2*r) for i in range(2*r)), "even cycles")

# Grow an explicitly found nonautomorphic paired graph to radius >3.
if example:
    base = dict(example)
    print("Nonautomorphic certificate:", base, "R-r =", radical(base["C"])-base["r"])
    for k in (4,8,14):
        n = base["n"]
        edges = [(i*n+u,i*n+v) for i in range(k) for u,v in base["edges"]]
        edges += [(i*n+u, ((i+1)%k)*n+u) for i in range(k) for u in range(n)]
        mate = tuple(((i+k//2)%k)*n+base["mate"][u] for i in range(k) for u in range(n))
        test(graph(k*n,edges), mate, "Cartesian cycle extensions")

for tag in sorted({tag for tag,key in stats}):
    print(tag, {key:v for (t,key),v in stats.items() if t==tag},
          "min irregular gap:",
          sp.expand(radical(best[tag][1])-best[tag][0]) if tag in best else "none")

# If a connected pair deletion is an even path, its radius is h-1 >= r.
# Its R is therefore >= r unless h=r+1. In that case even h exceptional
# deletions cost at most h*(3/2-sqrt(2)), less than the averaging gain r.
r = sp.symbols("r", integer=True, positive=True)
slack = sp.expand(r - (r+1)*(sp.Rational(3,2)-sp.sqrt(2)))
assert slack.subs(r,1).is_positive and slack.coeff(r).is_positive
print("Worst-case exceptional-path averaging slack when h=r+1:", slack)
```
