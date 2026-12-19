```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

def nullspace(rows, n, p):
    a = [row[:] for row in rows]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j] % p, -1, p)
        a[k] = [v * inv % p for v in a[k]]
        for i in range(len(a)):
            if i != k and (c := a[i][j] % p):
                a[i] = [(x - c*y) % p for x, y in zip(a[i], a[k])]
        pivots.append(j)
    basis = []
    for j in range(n):
        if j not in pivots:
            v = [0] * n
            v[j] = 1
            for i, k in enumerate(pivots):
                v[k] = -a[i][j] % p
            assert all(sum(x*y for x, y in zip(row, v)) % p == 0 for row in rows)
            basis.append(v)
    return basis

for p in (11, 13):
    y = [pow(t, (p+1)//2, p) for t in range(p)]
    b = next(t for t in range(2, p) if y[t] != t)
    pins = (0, 1, b)
    area = (y[b] - b*y[1]) % p
    assert area != 0
    free = [t for t in range(p) if t not in pins]

    chords = defaultdict(list)
    for i, j in combinations(range(p), 2):
        inv = pow(j-i, -1, p)
        s = (y[j]-y[i]) * inv % p
        chords[s].append((i, j, inv))
    slopes = sorted(chords)
    assert len(slopes) == (p+3)//2

    equations = {}
    for s, edges in chords.items():
        forms = []
        for i, j, inv in edges:
            row = [0] * p
            row[i], row[j] = -inv, inv
            forms.append(row)
        equations[s] = [[(row[t]-forms[0][t]) % p for t in free]
                        for row in forms[1:]]

    nullities, direction_hist = Counter(), Counter()
    seen = {}
    incidences = 0
    best = None
    for triple in combinations(slopes, 3):
        rows = [row for s in triple for row in equations[s]]
        basis = nullspace(rows, len(free), p)
        k = len(basis)
        nullities[k] += 1
        count = 0
        for lead in range(k):
            for tail in product(range(p), repeat=k-lead-1):
                coeff = (0,)*lead + (1,) + tail
                h = [0] * p
                for j, t in enumerate(free):
                    h[t] = sum(c*v[j] for c, v in zip(coeff, basis)) % p
                inv = pow(next(v for v in h if v), -1, p)
                h = tuple(v*inv % p for v in h)
                count += 1
                if h in seen:
                    assert set(triple) <= seen[h]
                    continue
                # Each entry z in fibers[s] represents exactly the direction (1,s,z).
                fibers = {s: sorted({(h[j]-h[i])*iv % p for i, j, iv in chords[s]})
                          for s in slopes}
                unsplit = frozenset(s for s in slopes if len(fibers[s]) == 1)
                assert set(triple) <= unsplit
                seen[h] = unsplit
                d = sum(map(len, fibers.values()))
                direction_hist[d] += 1
                if best is None or (d, h) < best[:2]:
                    t = next(t for t in free if h[t])
                    det = area*h[t] % p
                    assert det != 0
                    best = (d, h, fibers, (0, 1, b, t), det)
        assert count == (p**k-1)//(p-1)
        incidences += count

    assert incidences == sum(comb(len(u), 3) for u in seen.values())
    print("p =", p, "pins =", pins, "planar slopes =", slopes)
    print("triples =", sum(nullities.values()), "pinned nullity histogram =", dict(sorted(nullities.items())))
    print("triple/height incidences =", incidences, "distinct projective pinned heights =", len(seen))
    print("direction count -> distinct heights:", dict(sorted(direction_hist.items())))
    print("counterexamples (d <= p) =", sum(n for d, n in direction_hist.items() if d <= p))
    print("minimum among triple survivors: (d, h in t order, direction fibers, frame indices, determinant) =", best)
    print("Outside the triple search, at most two slopes are unsplit, so d >=", 2*len(slopes)-2)
```
