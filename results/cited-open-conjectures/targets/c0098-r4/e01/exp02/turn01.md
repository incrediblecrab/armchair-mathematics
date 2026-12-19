```python
from collections import Counter
from itertools import combinations

p, inf = 7, 7
edges = list(combinations(range(8), 2))
bit = {e: 1 << i for i, e in enumerate(edges)}
full = (1 << len(edges)) - 1

def matchings(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j in range(1, len(vertices)):
        for rest in matchings(vertices[1:j] + vertices[j+1:]):
            yield ((a, vertices[j]),) + rest

M = list(matchings(tuple(range(8))))
by_bye = [[] for _ in range(p)]
masks, rows, cyclic = [], [], {}
for i, m in enumerate(M):
    bye = next(a for a, b in m if b == inf)
    finite = [(a, b) for a, b in m if b != inf]
    by_bye[bye].append(i)
    masks.append(sum(bit[e] for e in m))
    slopes = []
    for a, b in finite:
        v = [0] * p
        inv = pow(b - a, -1, p)
        v[a], v[b] = -inv, inv
        slopes.append(v)
    eqs = [tuple((x-y) % p for x, y in zip(v, slopes[0])) for v in slopes[1:]]
    assert all(sum(r) % p == sum(t*x for t, x in enumerate(r)) % p == 0 for r in eqs)
    # Subtract a unique affine height to impose h(0)=h(1)=0.
    rows.append([r[2:] for r in eqs])
    if all((a+b-2*bye) % p == 0 for a, b in finite):
        cyclic[bye] = i
assert len(set(masks)) == len(M) == 105 and all(len(g) == 15 for g in by_bye)

def covers(bye=0, used=0, ids=()):
    if bye == p:
        assert used == full
        yield ids
        return
    for i in by_bye[bye]:
        if not (used & masks[i]):
            yield from covers(bye+1, used | masks[i], ids+(i,))

def normalized_kernel(ids):
    A = [list(r) for i in ids for r in rows[i]]
    pivots = []
    for j in range(5):
        k = len(pivots)
        u = next((u for u in range(k, len(A)) if A[u][j]), None)
        if u is None:
            continue
        A[k], A[u] = A[u], A[k]
        inv = pow(A[k][j], -1, p)
        A[k] = [x*inv % p for x in A[k]]
        for u, row in enumerate(A):
            if u != k and (c := row[j]):
                A[u] = [(x-c*y) % p for x, y in zip(row, A[k])]
        pivots.append(j)
    basis = []
    for j in range(5):
        if j not in pivots:
            v = [0] * 5
            v[j] = 1
            for k, col in enumerate(pivots):
                v[col] = -A[k][j] % p
            assert all(sum(x*y for x, y in zip(r, v)) % p == 0 for i in ids for r in rows[i])
            basis.append((0, 0, *v))
    return basis

def chord_certificate(points):
    directions = Counter()
    incident = [set() for _ in points]
    for i, j in combinations(range(p), 2):
        v = tuple((b-a) % p for a, b in zip(points[i], points[j]))
        scale = pow(next(x for x in v if x), -1, p)
        d = tuple(x*scale % p for x in v)
        directions[d] += 1
        incident[i].add(d)
        incident[j].add(d)
    return directions, all(len(s) == p-1 for s in incident)

hist, planar_types = Counter(), Counter()
candidate = None
cyclic_ids = tuple(cyclic[t] for t in range(p))
cyclic_seen = 0
for ids in covers():
    K = normalized_kernel(ids)
    hist[2+len(K)] += 1
    cyclic_seen += (ids == cyclic_ids)
    if len(K) == 1:
        dirs, cap = chord_certificate(list(zip(range(p), K[0])))
        planar_types[len(dirs), cap] += 1
    if len(K) >= 2 and candidate is None:
        P = list(zip(range(p), K[0], K[1]))
        dirs, cap = chord_certificate(P)
        assert len(dirs) <= p
        for i, j, k in combinations(range(1, p), 3):
            (a,b,c), (d,e,f), (g,h,l) = P[i], P[j], P[k]  # P[0] is the origin
            det = (a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g)) % p
            if det:
                candidate = (P, (0,i,j,k), det, sorted(dirs.items()), cap)
                break
        assert candidate is not None

assert cyclic_seen == 1
control = [(t, t*t % p, 0) for t in range(p)]
control_dirs, control_cap = chord_certificate(control)
print("Perfect matchings:", len(M), "labelled unordered factorizations:", sum(hist.values()))
print("Full height nullity -> factorization count:", sorted(hist.items()))
print("Maximum full nullity:", max(hist))
print("Nullity-three cases (planar direction count, is cap) -> count:", sorted(planar_types.items()))
print("Cyclic control: normalized kernel basis:", normalized_kernel(cyclic_ids))
print("Cyclic parabola: direction multiplicities:", sorted(control_dirs.items()), "cap:", control_cap)
print("Nonplanar candidate (points, frame indices, determinant mod 7, directions, cap):", candidate)
```
