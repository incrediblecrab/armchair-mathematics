```python
from itertools import permutations, product
from collections import Counter
from random import Random

def cycles(n):
    return [(0, *p) for p in permutations(range(1, n)) if p[0] < p[-1]]

def edges(o):
    return list(zip(o, o[1:] + o[:1]))

def norm(o):
    k = o.index(min(o))
    t = o[k:] + o[:k]
    return min(t, t[:1] + t[:0:-1])

def rooted(o, x, d):
    k = o.index(x)
    return tuple(o[(k+d*i) % len(o)] for i in range(len(o)))

def canonical(R, H):
    # A root join and a direction on each of its two rims fix both relabelings.
    best = None
    for i, j, d, f in product(range(7), range(5), (1,-1), (1,-1)):
        rows, cols = rooted(H[j], i, d), rooted(R[i], j, f)
        ri, ci = {v:k for k,v in enumerate(rows)}, {v:k for k,v in enumerate(cols)}
        key = (tuple(norm(tuple(ci[x] for x in R[v])) for v in rows),
               tuple(norm(tuple(ri[x] for x in H[v])) for v in cols))
        if best is None or key < best:
            best = key
    return best

def verify(E, W):
    E = [tuple(sorted(e)) for e in E]
    assert len(E) == len(set(E)) == len(W) and all(0 <= c < 6 for c in W)
    for c in range(6):
        F = {e for e,w in zip(E,W) if w == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if e[0] in U and e[1] in U} == F

def hept(o, gap, target):
    # At every port but the gap, precisely one of 4 and 5 is absent.
    # Flip the two colors so that 4 is absent at the target.
    k = o.index(gap)
    base = (4,1,5,1,4,1,5)
    w = tuple(base[(t-k) % 7] for t in range(7))
    t = o.index(target)
    if 4 in (w[t-1], w[t]):
        w = tuple(9-c if c >= 4 else c for c in w)
    free = {}
    for t,v in enumerate(o):
        unused = {4,5} - {w[t-1],w[t]}
        assert len(unused) == int(v != gap)
        free[v] = next(iter(unused), 0)
    assert free[target] == 4
    return w, free

def pent(o, free):
    for k,(u,v) in enumerate(edges(o)):
        if free[u] and free[u] == free[v]:
            base = (free[u],1,2,1,3)
            return tuple(base[(t-k) % 5] for t in range(5))
    raise AssertionError(("no usable pentagon edge", o, free))

def screen(R, H):
    B = set(R[0][:2])
    HW, avail = [], []
    for j,o in enumerate(H):
        gap = int(j in B)
        w, free = hept(o, gap, 1-gap)
        HW.append(w)
        avail.append(free)
    RW = [pent(o, [a[i] for a in avail]) for i,o in enumerate(R)]
    E = [(5*i+u,5*i+v) for i,o in enumerate(R) for u,v in edges(o)]
    E += [(35+5*u+j,35+5*v+j) for j,o in enumerate(H) for u,v in edges(o)]
    E += [(v,35+v) for v in range(35)]
    W = [c for w in RW+HW for c in w] + [0]*35
    assert len(E) == 105 and Counter(v for e in E for v in e) == {v:3 for v in range(70)}
    verify(E, W)
    return [''.join(map(str,w)) for w in RW+HW], tuple(W.count(c) for c in range(6))

P, Q = cycles(5), cycles(7)
R0, H0 = (P[0],)*7, (Q[0],)*5
print("natural: seven row words, five column words; joins all 0; class sizes",
      screen(R0, H0), flush=True)

# Exhaust all local inputs needed by the construction, independently of sampling.
local = Counter()
for o in Q:
    for g in (0,1):
        w,free = hept(o,g,1-g)
        verify(edges(o), w)
        local["heptagon"] += 1
for o in P:
    for pair in edges(o):
        B = set(pair)
        w = pent(o, [4 if j in B else 0 for j in range(5)])
        verify(edges(o), w)
        local["row 0"] += 1
        for p in P:
            w = pent(p, [0 if j in B else 4 for j in range(5)])
            verify(edges(p), w)
            local["row 1"] += 1
    for free in product((4,5), repeat=5):
        w = pent(o, free)
        verify(edges(o), w)
        local["other row"] += 1
print("exhaustive local checks", dict(local), flush=True)

rng = Random(705105)
def instances():
    yield "natural", R0, H0
    for o in P[1:]:
        yield "one pentagon changed", (o,)+R0[1:], H0
    for o in Q[1:]:
        yield "one heptagon changed", R0, (o,)+H0[1:]
    for _ in range(256):
        yield "independent orders", tuple(rng.choice(P) for _ in R0), tuple(rng.choice(Q) for _ in H0)

seen, counts = set(), Counter()
for tag,R,H in instances():
    key = canonical(R,H)
    if key not in seen:
        seen.add(key)
        screen(R,H)
        counts[tag] += 1
print("inequivalent full-graph screens verified", dict(counts))
print("total independently ordered rim presentations modulo local rotations/reversals",
      len(P)**7 * len(Q)**5)
```
