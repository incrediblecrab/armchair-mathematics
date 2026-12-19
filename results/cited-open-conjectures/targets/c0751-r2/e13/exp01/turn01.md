```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import comb

# Work in the pencil through one of the two doubled anchor colors, d.
# Quotienting by d leaves 10 sites: 8 singletons and 2 double fibers.
# A plane of the pencil groups quotient sites into parallel lines. Record
# the fiber sizes in order along each nonsingleton line.
def row_types():
    for n in range(2, 8):
        for h in range(3):
            for ix in combinations(range(n), h):
                w = tuple(1 + (i in ix) for i in range(n))
                if w <= w[::-1]:
                    yield w

rows = sorted(row_types())

def shapes(start=0, used_l=0, used_h=0, loss=0, parts=()):
    if loss in (2, 4, 6):
        yield parts
    for j in range(start, len(rows)):
        w = rows[j]
        l, h = w.count(1), w.count(2)
        if used_l+l <= 8 and used_h+h <= 2 and loss+len(w)-1 <= 6:
            yield from shapes(j, used_l+l, used_h+h, loss+len(w)-1, parts+(w,))

# Inside each spatial plane component, sweep the nonvertical secants in
# slope order. Every non-d color must swap precisely two disjoint pairs,
# in one component or two different components. Distinct components must
# use the same sweep. This tests a necessary condition, not stretchability.
@lru_cache(None)
def sweep(state):
    moves = [(r, i) for r, word in enumerate(state)
             for i in range(len(word)-1) if word[i] < word[i+1]]
    if not moves:
        return True
    for (r, i), (s, j) in combinations(moves, 2):
        if r == s and j == i+1:
            continue
        t = list(state)
        for k, a in ((r, i), (s, j)):
            v = list(t[k])
            v[a], v[a+1] = v[a+1], v[a]
            t[k] = tuple(v)
        if sweep(tuple(sorted(t))):
            return True
    return False

def feasible(parts):
    state = tuple(sorted(tuple(i for i, size in enumerate(w) for _ in range(size))
                         for w in parts))
    return sweep(state)

def signature(parts):
    ll = lh = hh = 0
    for w in parts:
        l, h = w.count(1), w.count(2)
        ll += comb(l, 2)
        lh += l*h
        hh += comb(h, 2)
    return ll, lh, hh

counts = Counter()
good = {}
for parts in shapes():
    ll, lh, hh = sig = signature(parts)
    e = ll + 2*lh + 4*hh
    m = 10 - sum(len(w)-1 for w in parts)
    counts[m, 'shapes'] += 1
    if e % 2:
        continue
    counts[m, 'even_edges'] += 1
    if not feasible(parts):
        continue
    counts[m, 'paired_sweep'] += 1
    r = 1 + e//2  # d plus the colors swapped during this sweep
    good[parts] = (sig, r, m)

ordinary = ((1, 1), (1, 1))
assert good[ordinary] == ((2, 0, 0), 2, 8)
print("Local pencil-plane types; rows may be independently centrally inverted")
for m in (8, 6, 4):
    print("m =", m, {k: counts[m,k] for k in ('shapes','even_edges','paired_sweep')})
print("Ordinary types:", [p for p, (_,r,_) in good.items() if r == 2])

# In the full pencil every unordered pair of quotient sites occurs in
# exactly one plane. Subtract the ordinary anchor plane: (28,16,1)
# becomes (26,16,1). Enumerate aggregate profiles by dynamic programming;
# reserve the unique plane containing the two double fibers (the special
# plane of d). Keep possible (number of planes, number of ordinary planes)
# as an exact set, not just independent min/max bounds.
others = sorted({sig for sig, r, m in good.values() if sig[2] == 0})
budget = (26, 16)
dp = {(0,0): {(0,0)}}
for a, b, _ in others:
    assert a+b > 0
    for x in range(a, budget[0]+1):
        for y in range(b, budget[1]+1):
            prev = dp.get((x-a,y-b))
            if prev:
                dp.setdefault((x,y), set()).update(
                    (k+1, o+int(a+2*b == 2)) for k,o in prev)

special = [(p,sig,r,m) for p,(sig,r,m) in good.items() if sig[2]]
survive = []
profiles = set()
for p,(a,b,_),r,m in special:
    options = dp.get((26-a,16-b), ())
    if options:
        survive.append(p)
        profiles.update((k+2,o+1) for k,o in options)
print("Special-plane shapes before/after quotient-pair budgets:", len(special), len(survive))
print("Surviving special shapes by (m, projective line size):",
      sorted(Counter((good[p][2],good[p][1]) for p in survive).items()))
print("Aggregate pencil profiles (total planes: possible ordinary counts):",
      {k: sorted(o for kk,o in profiles if kk==k) for k in sorted({k for k,o in profiles})})
```
