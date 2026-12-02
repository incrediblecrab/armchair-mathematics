```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

n, radius = 26, 6
V = range(n)
root = frozenset()
B = np.array([[int(j - i >= 4) for j in V] for i in V], dtype=np.int64)
I = np.eye(n, dtype=np.int64)
proof = {}
best = {}
orders = {"direct": (0, 4, 1, 3, 2), "reflected": (4, 0, 3, 1, 2)}

def edges(kind, s):
    walk = s + (s[0],) if kind == "blue" else tuple(s[i] for i in orders[kind])
    return tuple((min(u, v), max(u, v)) for u, v in zip(walk, walk[1:]))

def red_witness(F):
    # Both orientations require a red outer edge of span >= 4.
    for a, e in sorted(F):
        if e - a < 4:
            continue
        for b in range(a + 1, e - 2):
            for d in range(b + 2, e):
                if B[b, d] or (B[b, e] and B[a, d]):
                    continue
                for c in range(b + 1, d):
                    if not (B[b, e] or B[c, d]):
                        return "direct", (a, b, c, d, e)
                    if not (B[a, d] or B[b, c]):
                        return "reflected", (a, b, c, d, e)

def blue_witness(F):
    powers = [I, B]
    for _ in range(5):
        powers.append(powers[-1] @ B)
    closed = powers[6] * B
    count = int(closed.sum())
    record = (count, tuple(sorted(F)))
    k = len(F)
    if k not in best or record < best[k]:
        best[k] = record
    if count:
        a, e = map(int, np.argwhere(closed)[0])
        path = [a]
        for remaining in range(5, -1, -1):
            u = path[-1]
            path.append(next(v for v in range(u + 1, e + 1)
                             if B[u, v] and powers[remaining][v, e]))
        return "blue", tuple(path)

def search(F):
    if F in proof:
        return None
    w = red_witness(F) or blue_witness(F)
    if w is None:
        return F
    proof[F] = w
    if len(F) < radius:
        for edge in edges(*w):
            if edge not in F:
                B[edge] ^= 1
                hit = search(F | {edge})
                B[edge] ^= 1
                if hit is not None:
                    return hit
    return None

# Independent census from the color rule, not the search matrix or its powers.
def census(F):
    r = [[(j - i < 4) ^ ((i, j) in F) for j in V] for i in V]
    direct = reflected = 0
    for a, b, c, d, e in combinations(V, 5):
        if r[a][e] and r[b][d]:
            direct += r[b][e] and r[c][d]
            reflected += r[a][d] and r[b][c]
    cycles = [(a,b,c,d,e,f,g) for a,b,c,d,e,f,g in combinations(V, 7)
              if not (r[a][b] or r[b][c] or r[c][d] or r[d][e]
                      or r[e][f] or r[f][g] or r[a][g])]
    return (direct, reflected, len(cycles)), cycles[:8]

base_counts, base_cycles = census(root)
assert base_counts == (0, 0, 8)
print("baseline (red direct, red reflected, blue); cycles:", base_counts, base_cycles)
hit = search(root)
if hit is not None:
    counts, _ = census(hit)
    assert counts == (0, 0, 0)
    print("COUNTEREXAMPLE: toggle", sorted(hit), "from red iff span < 4")
    print("independent subset counts:", counts, "over", comb(n,5), "and", comb(n,7), "subsets")
else:
    # Check the exhaustion certificate without B or either witness finder.
    # Any avoiding target extending F must toggle an unflipped edge of its witness.
    assert root in proof
    stats = Counter()
    for F, (kind, s) in proof.items():
        assert tuple(sorted(set(s))) == s and 0 <= s[0] <= s[-1] < n
        assert len(s) == (7 if kind == "blue" else 5)
        E = edges(kind, s)
        assert all(((v-u >= 4) ^ ((u,v) in F)) == (kind == "blue") for u,v in E)
        if len(F) < radius:
            assert all((F | {edge}) in proof for edge in E if edge not in F)
        stats[len(F), kind] += 1
    print("EXHAUSTED; checked obstruction certificates:", len(proof))
    print("covered colorings:", sum(comb(comb(n,2), k) for k in range(radius+1)))
    print("depth | direct, reflected, blue witness nodes | least blue count among visited red-free nodes")
    for k in range(radius+1):
        print(k, tuple(stats[k, t] for t in ("direct", "reflected", "blue")),
              best[k][0] if k in best else None)
    count, k, flips = min((c, k, f) for k, (c, f) in best.items())
    counts, cycles = census(frozenset(flips))
    assert counts == (0, 0, count)
    print("closest visited red-free example by blue count: flips", flips,
          "counts", counts, "first surviving cycles", cycles)
```
