```python
from itertools import product
from collections import Counter

# Exact joint-rim projections when every pre-fan triangle is marked.
# Necessity: its degree-three tip sees the three face colors.
# Sufficiency off the apices: assigning every tip the missing color puts
# every non-apex vertex in a four-colored K4, regardless of the apex colors.
def canon(seq):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in seq)

def cycle_ok(r):
    return all(r[i] != r[(i+1) % 7] for i in range(7))

cycles = [r for r in product(range(4), repeat=7) if cycle_ok(r)]
rims = [r for r in cycles if r == canon(r)]
inners = [(s,h) for s in cycles for h in range(4) if h not in s]
assert (len(cycles),len(rims),len(inners)) == (2184,91,504)

def mask(xs):
    return sum(1 << c for c in set(xs))

tables = []
for r in rims:
    sectors = []
    for i in range(7):
        j = (i+1) % 7
        a,b = r[i],r[j]
        allow = [0,0,0]
        for k,(s,h) in enumerate(inners):
            c,d = s[j],s[i]
            if a == d or b == c:  # matching rungs
                continue
            if a != c:
                allow[0] |= 1 << k
            if b != d:
                allow[1] |= 1 << k
            if len({a,b,c,d}) < 4:  # missing color available at square center
                allow[2] |= 1 << k
        sectors.append(allow)
    A,B,x = mask(r[1:4]),mask(r[4:7]),r[0]
    tables.append((r,sectors,A,B,x))

# Hold both triples fixed, in named colors, varying only x.
special = [canon((x,0,1,0,2,3,2)) for x in (1,3)]
assert special[0] != special[1]
conflict = Counter()
coverage = Counter()
extrema = {}
examples = {}
for w in product(range(3), repeat=7):
    traces = {}
    counts = Counter()
    for r,sectors,A,B,x in tables:
        innerbits = (1 << len(inners))-1
        for i,t in enumerate(w):
            innerbits &= sectors[i][t]
        if not innerbits:
            continue
        left = (A | (1 << x)).bit_count() >= 3
        right = (B | (1 << x)).bit_count() >= 3
        traces[r] = (A,B,x,left,right)
        counts["feasible"] += 1
        if left and right:
            counts["joint"] += 1
            if A.bit_count() == B.bit_count() == 3:
                counts["both rainbow"] += 1
            if A.bit_count() == B.bit_count() == 2:
                counts["both need x"] += 1
    flags = tuple(r in traces for r in special)
    for r,expected in zip(special,((False,True),(True,False))):
        if r in traces:
            assert traces[r][-2:] == expected
    conflict[flags] += 1
    for key in ("feasible","joint","both rainbow","both need x"):
        val = counts[key]
        coverage[key] += bool(val)
        if key not in extrema:
            extrema[key] = [(val,w),(val,w)]
        if val < extrema[key][0][0]:
            extrema[key][0] = (val,w)
        if val > extrema[key][1][0]:
            extrema[key][1] = (val,w)
    if all(flags) and counts["joint"] and "conditional" not in examples:
        good = next(r for r,v in traces.items() if all(v[-2:]))
        examples["conditional"] = (w,good,dict(counts))
print("Fully marked, exact projections; 24 named rim traces per canonical trace.")
print("Geometries extending fixed disjoint triples at (x=1,x=3):", sorted(conflict.items()))
print("Number of geometries with each kind of trace:", dict(coverage))
print("Min/max canonical trace counts with attaining words:", extrema)
print("First conditional conflict with a successful alternative rim:", examples)
```
