```python
from itertools import combinations_with_replacement
from collections import Counter

E = 255
A,B,C,D = 3,12,48,192
bad = (A|B,A|C,A|D,B|C,B|D)
minus = (A,B,C|D,A|B|C,A|B|D)
bases = [b for b in range(256) if b.bit_count()==4 and b not in bad]
r = [max((s&b).bit_count() for b in bases) for s in range(256)]
bits = [[1<<i for i in range(8) if s>>i&1] for s in range(256)]
flats = [f for f in range(E) if all(r[f|i]>r[f] for i in bits[E^f])]
order = sorted(range(256),key=int.bit_count,reverse=True)
def delta(t):
    return sum(t[f] for f in bad)-sum(t[f] for f in minus)

# Look for a coordinate-rank witness with only two cone-preserving
# linear factors. For each flat f one can sum the supporting normals
# of the hyperplanes containing f to obtain a form supported on E\f.
# Model: d_i columns for each i, with identical allowed rows inside
# each block. Enumerate potential row masks via cyclic flats.
def presentation(t):
    n = t[E]
    d = {i:t[i] for i in bits[E]}
    rows = []
    for f in order:
        if not all(t[f|i]>t[f] for i in bits[E^f]):
            continue
        if not all(t[f]-t[f^i]<d[i] for i in bits[f]):
            continue
        need = n-t[f]-sum(f&g==f for g in rows)
        if need<0:
            return None
        rows.extend([f]*need)
    if len(rows)!=n:
        return None
    # Exact generic ranks by the bipartite matching min-cut formula.
    # A finite cut pays d_i for excluded column blocks and one per
    # row neighboring the retained blocks.
    q = [sum(bool(s & (E^g)) for g in rows) for s in range(256)]
    for s in range(1,256):
        q[s] = min([q[s]]+[q[s^i]+d[i] for i in bits[s]])
    return tuple(rows) if q==t else None

found = []
passed = 0
for f,g in combinations_with_replacement(flats,2):
    t = [r[s]+int(bool(s&(E^f)))+int(bool(s&(E^g))) for s in range(256)]
    if delta(t)<0:
        continue
    passed += 1
    rows = presentation(t)
    if rows is not None:
        found.append((f,g,rows))
print("linear-factor pairs passing fixed Ingleton:",passed)
print("masked-matrix witnesses:",len(found),found[:4])

# Also test actual quadratic directional derivatives, first along an
# arbitrary nonnegative coordinate mask, then along another such mask.
# The resulting positive monomial supports determine all subset degrees.
seen = set()
quad = []
pairmasks = [s for s in range(256) if s.bit_count()==2]
for u in range(1,256):
    # First derivative support.
    triples = {b^i for b in bases for i in bits[b&u]}
    for v in range(u,256):
        pairs = frozenset(a^i for a in triples for i in bits[a&v])
        if not pairs or pairs in seen:
            continue
        seen.add(pairs)
        t = [r[s]+max((s&a).bit_count() for a in pairs) for s in range(256)]
        if delta(t)>=0:
            rows = presentation(t)
            if rows is not None:
                quad.append((u,v,rows))
print("quadratic derivative supports tested:",len(seen))
print("masked-matrix witnesses for derivatives:",len(quad),quad[:4])
```
