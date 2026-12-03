```python
from pathlib import Path
from itertools import product
from collections import Counter

# Look only for task inputs in the working directory or named task-data directories.
root = Path.cwd()
terms = ("12030002", "seed", "triang", "frame", "flip", "nonstack", "graph", "disk")
candidates = []
for d in [root, root/"data", root/"inputs", root/"artifacts", root/"files"]:
    if d.is_dir():
        candidates.extend(str(p.relative_to(root)) for p in d.iterdir()
                          if p.is_file() and any(t in p.name.lower() for t in terms))
print("candidate seed or generator files:", sorted(set(candidates)))

# Vertex order a,x,b,y,z,g0,g1,g2,g3; z is the path midpoint.
triangles = [(0,1,4), (1,2,4), (2,3,4), (3,0,4)]
N = [set() for _ in range(9)]
for i, tri in enumerate(triangles):
    face = (*tri, 5+i)
    for u in face:
        N[u].update(v for v in face if v != u)
def canon(word):
    ren = {}
    return tuple(ren.setdefault(c, len(ren)) for c in word)

# Check all rim words up to color renaming, with all labeled interior assignments.
# "internal" ignores only the four rim neighborhood tests, not the guard tests.
for rim, multiplicity in sorted(Counter(canon(r) for r in product(range(4), repeat=4)).items()):
    internal = full = 0
    witness = None
    for tail in product(range(4), repeat=5):
        word = rim + tail
        masks = [sum(1 << c for c in {word[u] for u in nb}) for nb in N]
        ok = [m.bit_count() >= min(3,len(nb)) for m,nb in zip(masks,N)]
        if all(ok[4:]):
            internal += 1
            if all(ok[:4]):
                full += 1
                if witness is None:
                    witness = (''.join(map(str,word)), masks)
    if internal:
        print("rim", ''.join(map(str,rim)), "orbit", multiplicity,
              "extensions per fixed rim: internal", internal, "all vertices", full,
              "first full witness and neighborhood masks", witness)
    else:
        assert full == 0
```
