```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

def kernel(rows, p):
    a = [[v % p for v in row] for row in rows]
    pivots = []
    for j in range(p):
        r = len(pivots)
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [v * inv % p for v in a[r]]
        for i in range(len(a)):
            if i != r and (c := a[i][j]):
                a[i] = [(v - c * w) % p for v, w in zip(a[i], a[r])]
        pivots.append(j)
    basis = []
    for j in range(p):
        if j not in pivots:
            v = [0] * p
            v[j] = 1
            for i, col in enumerate(pivots):
                v[col] = -a[i][j] % p
            basis.append(v)
    return basis

def projective_heights(basis, p):
    for j, v in enumerate(basis):
        tail = basis[j+1:]
        for coeffs in product(range(p), repeat=len(tail)):
            h = [(v[i] + sum(c*w[i] for c, w in zip(coeffs, tail))) % p
                 for i in range(p)]
            scale = pow(next(z for z in h if z), -1, p)
            yield tuple(scale*z % p for z in h)

for p in (7, 11, 13):
    f = [pow(x, (p+1)//2, p) for x in range(p)]
    edges = defaultdict(list)
    for x, y in combinations(range(p), 2):
        inv = pow(y-x, -1, p)
        s = (f[y]-f[x])*inv % p
        edges[s].append((x, y, inv))
    slopes = sorted(edges)
    assert len(slopes) == (p+3)//2

    constraints = {}
    for s, es in edges.items():
        rows = []
        for x, y, inv in es:
            row = [0]*p
            row[x], row[y] = -inv, inv
            rows.append(row)
        constraints[s] = [[a-b for a, b in zip(row, rows[0])] for row in rows[1:]]

    # The projected points at 0, 1, n are noncollinear, so each height
    # modulo span{1,x,f} has exactly one representative zero at all three.
    n = next(x for x in range(2, p) if f[x] != x)
    area = (f[n] - n*f[1]) % p
    assert area
    pins = [[int(i == j) for i in range(p)] for j in (0, 1, n)]
    dims, occurrences, hist = Counter(), Counter(), Counter()
    results = {}
    for triple in combinations(slopes, 3):
        rows = [row for s in triple for row in constraints[s]]
        dim = len(kernel(rows, p))
        basis = kernel(rows + pins, p)
        assert len(basis) == dim-3
        dims[dim] += 1
        for h in projective_heights(basis, p):
            occurrences[h] += 1
            if h not in results:
                fibers = {s: sorted({(h[y]-h[x])*inv % p for x, y, inv in es})
                          for s, es in sorted(edges.items())}
                count = sum(map(len, fibers.values()))
                t = next(i for i, z in enumerate(h) if z)
                det = area*h[t] % p
                assert h[0] == h[1] == h[n] == 0 and det
                results[h] = (count, fibers, (0, 1, n, t), det)
                hist[count] += 1
            assert all(len(results[h][1][s]) == 1 for s in triple)

    for h, (_, fibers, _, _) in results.items():
        assert occurrences[h] == comb(sum(len(v) == 1 for v in fibers.values()), 3)
    print(f"p={p} slopes={slopes} triples={sum(dims.values())} "
          f"kernel_dimension_hist={dict(sorted(dims.items()))}")
    print(f"  per_triple_reps={sum(occurrences.values())} distinct_reps={len(results)} "
          f"direction_count_hist={dict(sorted(hist.items()))} hits={sum(hist[d] for d in hist if d <= p)}")
    if results:
        best = min(hist)
        for h, (d, fibers, frame, det) in sorted(results.items()):
            if d <= p or (d == best and h == min(k for k in results if results[k][0] == best)):
                print(f"  directions={d} h={h} frame_x={frame} det_mod_p={det} "
                      f"slope_pairs={[(s,z) for s,vals in fibers.items() for z in vals]}")
```
