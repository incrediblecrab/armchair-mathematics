```python
from collections import Counter
from itertools import combinations
from math import comb

def layer(n, k):
    return {x for x in range(1 << n) if x.bit_count() == k}

def trace(F, p):
    return {x & p for x in F}

def below(x, y):
    return x != y and (x & y) == x

def chain(F):
    for b in sorted(F):
        a = next((x for x in F if below(x, b)), None)
        if a is not None:
            c = next((x for x in F if below(b, x)), None)
            if c is not None:
                return a, b, c
    return None

# At size 85, splitting any coordinate gives a projection U (VC <= 3)
# and a duplicated slice D (antichain, VC <= 2), with |U|+|D|=85.
# Certify the bound and equality structure needed for D on seven points.
slacks = Counter()
for mask in range(256):
    F = {x for x in range(8) if mask >> x & 1}
    if any(below(a, b) for a in F for b in F):
        continue
    h1 = sum(len(trace(F, 1 << i)) == 2 for i in range(3))
    slack = 3 * bool(F) + 2 * h1 - 3 * len(F)
    elementary = len(F) <= 1 or F in (layer(3, 1), layer(3, 2))
    assert slack >= 0 and ((slack == 0) == elementary)
    slacks[slack] += 1
print("three-point antichains by scaled slack:", sorted(slacks.items()))

# For any triple, its nonempty slice indices on the four outside points
# have VC <= 2, and indices shattering a given singleton have VC <= 1.
sauer = lambda n, d: sum(comb(n, k) for k in range(d + 1))
bound_D = sauer(4, 2) + 2 * sauer(4, 1)
bound_U = sauer(7, 3)
print("split bounds D,U:", bound_D, bound_U)
assert (bound_D, bound_U) == (21, 64)

# Equality forces every three-face slice of D elementary. Since the
# radius-one balls of 21 centers cannot be disjoint, D contains a swap
# pair. Up to permutation its only parameter is the common rank r.
assert 21 * 8 > 128
surviving_ranks = []
for r in range(1, 7):
    L = layer(7, r)
    a = (1 << r) - 1
    D = {a, a ^ (1 << (r-1)) ^ (1 << r)}
    groups = []
    for p in sorted(layer(7, 3)):
        for t in sorted({x & ~p for x in L}):
            g = {x for x in L if x & ~p == t}
            if len(g) >= 3:
                groups.append(g)
    while True:
        extra = set().union(*(g for g in groups if len(g & D) >= 2))
        if extra <= D:
            break
        D |= extra
    assert D == L
    vc = max(p.bit_count() for p in range(128)
             if len(trace(D, p)) == 1 << p.bit_count())
    print("swap rank, forced layer size, VC:", r, len(D), vc)
    if len(D) == 21 and vc <= 2:
        surviving_ranks.append(r)
assert surviving_ranks == [2, 5]

# Each coordinate now forces both endpoints of every edge with bases
# of its assigned rank. Check all assignments and every possible extra
# vertex in the chain-free branches directly by strict inclusion.
forced = {}
for i in range(8):
    for r in surviving_ranks:
        bases = {x for x in layer(8, r) if not x & (1 << i)}
        forced[i, r] = bases | {x | (1 << i) for x in bases}
outcomes = Counter()
for sig in range(256):
    F = set().union(*(forced[i, 5 if sig >> i & 1 else 2] for i in range(8)))
    if chain(F) is not None:
        outcomes["forced strict triple"] += 1
        continue
    extras = [x for x in range(256) if x not in F and chain(F | {x}) is None]
    assert not extras and len(F) == 84
    outcomes["maximal at 84"] += 1
    miss = Counter(tuple(sorted(set(y for y in range(256) if not y & ~p)
                                - trace(F, p))) for p in layer(8, 4))
    print("chain-free signature, size, number of four-probes, missing on [4]:",
          sig, len(F), sum(miss.values()), sorted(set(range(16)) - trace(F, 15)))
print("orientation certificate:", sorted(outcomes.items()))
assert outcomes == {"forced strict triple": 254, "maximal at 84": 2}
```
