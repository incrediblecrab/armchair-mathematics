```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from importlib.metadata import version
from hashlib import sha256
import json, platform

# Independently audit coverage: start with *all* disjoint degree classes
# allowed by the paper's k+1 bound, not the supplied list of survivors.
splits = []
for x in range(4, 14):
    for y in range(x, 14-x):
        z = 13-x-y
        copies = 13+z
        hmax = copies - (copies+6)//7
        for t in range(x*y+1):
            hmin = max(x,y)+4*z+t
            if hmin <= hmax and t >= max(0,3-z):
                splits.append((x,y,z,t,hmin,hmax))
print("all surviving numerical cases:", splits)

@lru_cache(None)
def canonical(rows):
    # Nonisolated columns were already renumbered consecutively.
    w = max(rows).bit_length()
    return min(tuple(sorted((sum(1<<perm[j] for j in range(w) if row>>j&1)
                             for row in rows), reverse=True))
               for perm in permutations(range(w)))

def key(edges):
    cols = {v:i for i,v in enumerate(sorted({v for _,v in edges}))}
    rows = {}
    for u,v in edges:
        rows[u] = rows.get(u,0) | 1<<cols[v]
    return canonical(tuple(sorted(rows.values())))

# This enumeration does not pre-fix a matching or assume any orbit types.
orbits = {}
for x,y,z,t,hn,hm in splits:
    counts = Counter()
    for edges in combinations(((u,v) for u in range(x) for v in range(y)),t):
        if any(len({u for u,v in m}) == len({v for u,v in m}) == 3-z
               for m in combinations(edges,3-z)):
            counts[key(edges)] += 1
    orbits[x,y,z,t] = counts

reps = [(5,8,0,3,"02 11 20"),(6,7,0,3,"02 11 20"),
        (6,7,0,4,"02 11 20 30"),(6,7,0,4,"02 10 11 20"),
        (6,7,0,4,"03 12 21 30"),(6,7,0,4,"03 12 20 21"),
        (6,6,1,2,"01 10")]
# The replayable certificate is Turn 4's deterministic build(pat), followed
# by Glucose4 with_proof=True and no assumptions. Every final run had zero
# cuts, so no incidental model ordering or cut log is needed for replay.
proofs = [
    (1540,"cab8d1923329fc3ec582feb3c6629c4b8ccc254ac1896915fa60e57ecaa7152d"),
    (112206,"ba8245ff5ccf165e83d0366d64fb0b155424d49076c86f1d266f012111fa54a3"),
    (2317,"884718dfb1900f2a9999ba45c3749d3188493862f4ab164d00110ed4c5ad8a8d"),
    (3525,"2b1f9a6efcbe99adf35c930ecc8595d609b7d5c4fb8e9a97bd2969d055ca74fa"),
    (2510,"44e7d66629bf439b1c40749da7e77aa1584becafc5cdf7dab1aca62272551f3b"),
    (3048,"cab7fcd9cb491d5b5d9912edcf8f7624066fedc67e8fcc1fb9cfd4e6ee7ddb1f"),
    (1648,"2b572231c2d60be62d2ef0740f2c9589e0444fd7c1877a80bb4cc219b3b9885b")]
manifest = []
for i,(x,y,z,t,rep) in enumerate(reps):
    k = key([tuple(map(int,a)) for a in rep.split()])
    n = orbits[x,y,z,t].pop(k)
    steps,h = proofs[i]
    manifest.append([i,x,y,z,t,rep,n,steps,h])
    print(f"P{i}: {rep}; labelled interfaces={n}; checked RUP additions={steps}")
assert all(not c for c in orbits.values())
print("total labelled interfaces:",sum(a[6] for a in manifest))
print("total checked additions:",sum(a[7] for a in manifest))
print("Python",platform.python_version(),"python-sat",version("python-sat"))
print("manifest_sha256:",sha256(json.dumps(manifest,separators=(",",":")).encode()).hexdigest())
```
