```python
from collections import Counter, defaultdict
from itertools import combinations, product

def kernel(rows, n, p):
    a = [[x % p for x in row] for row in rows]
    pivots = []
    for j in range(n):
        r = len(pivots)
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for i in range(len(a)):
            if i != r and (v := a[i][j]):
                a[i] = [(x - v*y) % p for x, y in zip(a[i], a[r])]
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
    f = [pow(t, (p+1)//2, p) for t in range(p)]
    u = next(t for t in range(2, p) if f[t] != t)
    # The base points at 0, 1, u are noncollinear, so each height
    # modulo span{1,t,f} has exactly one representative zero there.
    det = (f[u] - u*f[1]) % p
    assert det
    free = [t for t in range(p) if t not in (0, 1, u)]
    index = {t: j for j, t in enumerate(free)}
    edges = defaultdict(list)
    for t, s in combinations(range(p), 2):
        inv = pow(s-t, -1, p)
        edges[(f[s]-f[t])*inv % p].append((t, s, inv))
    assert 2*len(edges) - p == 3

    dims, counts = Counter(), Counter()
    seen = set()
    occurrences = 0
    best = None
    for triple in combinations(sorted(edges), 3):
        rows = []
        n = len(free) + 3
        for j, m in enumerate(triple):
            for t, s, inv in edges[m]:
                row = [0]*n
                if s in index:
                    row[index[s]] = 1
                if t in index:
                    row[index[t]] = -1
                row[len(free)+j] = -(s-t)
                rows.append(row)
        basis = kernel(rows, n, p)
        d = len(basis)
        dims[d] += 1
        for i in range(d):
            for tail in product(range(p), repeat=d-i-1):
                coeff = (1,) + tail
                h = [0]*p
                for t in free:
                    h[t] = sum(b*bvec[index[t]] for b, bvec in zip(coeff, basis[i:])) % p
                scale = pow(next(x for x in h if x), -1, p)
                h = tuple(x*scale % p for x in h)
                occurrences += 1
                if h in seen:
                    continue
                seen.add(h)
                directions = sorted({(1, m, (h[s]-h[t])*inv % p)
                                     for m in edges for t, s, inv in edges[m]})
                assert all(sum(v[1] == m for v in directions) == 1 for m in triple)
                k = len(directions)
                counts[k] += 1
                if best is None or k < best[0]:
                    w = next(t for t in free if h[t])
                    best = (k, h, directions, (0, 1, u, w), det*h[w] % p)

    assert occurrences == sum(v*(p**d-1)//(p-1) for d, v in dims.items())
    print("p =", p, "anchors =", (0, 1, u), "slopes =", sorted(edges))
    print("quotient dimension -> number of slope triples:", dict(sorted(dims.items())))
    print("nonplanar projective classes: with repetitions =", occurrences, "distinct =", len(seen))
    print("direction count -> distinct classes:", dict(sorted(counts.items())))
    print("classes with at most p directions:", sum(v for k, v in counts.items() if k <= p))
    print("minimum among tested classes (count, height, directions, frame indices, determinant):", best)
```
