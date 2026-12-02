```python
from collections import Counter
from itertools import combinations, product
from math import comb
import numpy as np

def certificate(p, points):
    assert len(set(points)) == len(points) == p
    frame = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert set(frame) <= set(points)
    a, b, c = [tuple(x-y for x, y in zip(q, frame[0])) for q in frame[1:]]
    det = (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
           + a[2]*(b[0]*c[1]-b[1]*c[0])) % p
    counts = Counter()
    for u, v in combinations(points, 2):
        w = tuple((y-x) % p for x, y in zip(u, v))
        inv = pow(next(z for z in w if z), -1, p)
        counts[tuple(z*inv % p for z in w)] += 1
    assert det != 0 and sum(counts.values()) == comb(p, 2) and len(counts) <= p
    return dict(p=p, points=points, frame=frame, determinant=det,
                directions=len(counts), multiplicities=sorted(counts.items()))

def search(p):
    pts = list(product(range(p), repeat=3))
    index = {q: i for i, q in enumerate(pts)}
    reps = [q for q in pts if next((v for v in q if v), 0) == 1]
    assert len(reps) == p*p+p+1 < 255
    ids = np.full((p, p, p), 255, dtype=np.uint8)
    for i, r in enumerate(reps):
        for h in range(1, p):
            ids[tuple(h*v % p for v in r)] = i
    assert np.count_nonzero(ids == 255) == 1
    coords = np.array(pts, dtype=np.int16)
    rows = [ids[tuple(((coords-q) % p).T)].tobytes() for q in coords]
    bits = tuple(1 << i for i in range(len(reps)))
    tested = 0

    for family, ts in [('triple', range(2, p)), ('parallel', range(1, p))]:
        for t in ts:
            fifth = (t, 0, 0) if family == 'triple' else (t, 1, 0)
            seed = tuple(index[q] for q in
                         [(0,0,0), (1,0,0), (0,1,0), (0,0,1), fifth])
            mask = 0
            for u, v in combinations(seed, 2):
                mask |= bits[rows[u][v]]
            root = []
            for v in range(len(pts)):
                if v not in seed:
                    m = mask
                    for u in seed:
                        m |= bits[rows[u][v]]
                    if m.bit_count() <= p:
                        root.append((v, m))
            visited = Counter()
            expanded = Counter()

            def dfs(chosen, eligible):
                k = len(chosen)
                visited[k] += 1
                need = p-k
                if len(eligible) < need:
                    return None
                expanded[k] += 1
                if need == 1:
                    return chosen + (eligible[0][0],)
                for i in range(len(eligible)-need+1):
                    x, mx = eligible[i]
                    row = rows[x]
                    # mx and my already include every direction of chosen.
                    children = [(y, m) for y, my in eligible[i+1:]
                                if (m := mx | my | bits[row[y]]).bit_count() <= p]
                    hit = dfs(chosen + (x,), children)
                    if hit is not None:
                        return hit
                return None

            hit = dfs(seed, root)
            if hit is not None:
                print("COUNTEREXAMPLE", certificate(p, [pts[i] for i in hit]), flush=True)
                return True
            tested += 1
            print(p, family, t, "seed_dirs", mask.bit_count(), "eligible", len(root),
                  "visited_by_size", dict(sorted(visited.items())),
                  "expanded_by_size", dict(sorted(expanded.items())), flush=True)
    assert tested == (p-2)+(p-1)
    print("EXHAUSTED", p, "seeds", tested, "survivors", 0, flush=True)
    return False

for prime in (11, 13):
    if search(prime):
        break
```
