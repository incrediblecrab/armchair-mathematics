```python
from itertools import product

# Can the all-length transfer already proved for the 12 tiles certify
# independent markings on every bounded face of the same three shapes?
# Compare records pointwise at identical colors of BOTH rungs and the hub.
def sat(m):
    return 15 if m.bit_count() >= 3 else m

def dominates(x, y):
    return all((a & b) == b for a,b in zip(x,y))

def table(shape, marked):
    h,a,b,A,B,q = range(6)
    quad = (a,b,B,A)
    faces = [(h,a,A)] + (
        [(a,b,B),(a,B,A)] if shape == 0 else
        [(a,b,A),(b,B,A)] if shape == 1 else
        [(quad[i],quad[(i+1)%4],q) for i in range(4)])
    marks = [f for i,f in enumerate(faces) if marked >> i & 1]
    n = 5 + (shape == 2)
    nb = [set() for _ in range(n)]
    for f in faces:
        for i,v in enumerate(f):
            nb[v].update((f[(i+1)%3],f[(i+2)%3]))
    out = {}
    for tail in product(range(4), repeat=n-1):
        col = (0,) + tail
        if any(len({col[v] for v in f}) != 3 for f in marks):
            continue
        masks = [sum(1 << c for c in {col[u] for u in us}) for us in nb]
        # The missing fourth color makes EVERY touched corner see >=3.
        # Thus this assignment dominates every other choice for the guards
        # of this base coloring; guard colors are not shared across a cut.
        for f in marks:
            missing = 15 ^ sum(1 << col[v] for v in f)
            for v in f:
                masks[v] |= missing
        if shape == 2 and masks[q].bit_count() < 3:
            continue
        key = col[a],col[b],col[A],col[B]
        ms = tuple(sat(masks[v]) for v in (a,b,A,B,h))
        out.setdefault(key,set()).add(ms)
    return {k:tuple(x for x in vs if not any(x != y and dominates(y,x) for y in vs))
            for k,vs in out.items()}

tiles = [(s,m) for s in range(3) for m in range(32 if s == 2 else 8)]
tabs = {t:table(*t) for t in tiles}
def includes(big,small):
    return all(k in big and all(any(dominates(y,x) for y in big[k]) for x in xs)
               for k,xs in small.items())

rel = {t:{u for u in tiles if includes(tabs[t],tabs[u])} for t in tiles}
old = [(s, int(bool(f&2)) + ((30 if s == 2 else 6) if f&1 else 0))
       for s in range(3) for f in range(4)]
assert len(set(old)) == 12
sub = {t:next((u for u in old if u in rel[t]),None) for t in tiles}
hard = [t for t in tiles if sub[t] is None]
print("Included by a witness transfer FROM one of the 12 certified tiles:",
      len(tiles)-len(hard),"/",len(tiles))
print("Uncovered (shape, face mask):",hard)
print("A minimal alphabet sufficient for all 48 (one representative per minimal table):",
      [t for t in tiles if not any(t not in rel[u] or u<t for u in rel[t] if u!=t)])
```

