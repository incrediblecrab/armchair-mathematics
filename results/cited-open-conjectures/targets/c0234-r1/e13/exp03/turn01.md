```python
from collections import defaultdict, Counter
from functools import cache
from itertools import product
from math import prod

F = range(1, 7)
groups = defaultdict(list)
for b, c, d in product(F, repeat=3):
    groups[(b+c+d) % 7, b*d % 7].append((b, c, d))

@cache
def boundary(S, P, b, dprev):
    return [(a, fprev) for a, fprev in product(F, repeat=2)
            if (a + fprev + S) % 7 == 0
            and (b*a + dprev*fprev - P + S*S) % 7 == 0]

counts = Counter()
hist = [0]*7
best = None
best_rank = None
for (S, P), group in sorted(groups.items()):
    for t in product(group, repeat=3):
        counts["ordered interior triples"] += 1
        opts = [boundary(S, P, t[i][0], t[i-1][2]) for i in range(3)]
        if not all(opts):
            continue
        counts["boundary-feasible triples"] += 1
        singular = any(t[i][0] == t[i-1][2] for i in range(3))
        for u in product(*opts):
            # u[i] is (a_i, f_{i-1}), so f_i belongs to u[i+1].
            cells = tuple((u[i][0], *t[i], u[(i+1) % 3][1]) for i in range(3))
            residue = sum(map(prod, cells)) % 7
            hist[residue] += 1
            counts["completions with a singular interface"] += int(singular)
            if residue:
                continue
            counts["hits with a singular interface"] += int(singular)
            counts["hits with one common symmetric interior"] += int(
                len(set(t)) == 1 and t[0][0] == t[0][2])
            rank = (sum(b != d for b, c, d in t), len(set(t)), not singular)
            if best_rank is None or rank > best_rank:
                best_rank, best = rank, (S, P, cells)

print("groups:", len(groups), "counts:", dict(counts))
print("completed labeled words by sum residue 0..6:", hist)
if best is None:
    print("Five-edge substitution exhausted without a hit; unrestricted split required.")
else:
    S, P, cells = best
    e = sum(cells, ())
    print("S, P, cells:", S, P, cells)
    print("three cell products mod 7:", [prod(cell) % 7 for cell in cells])

    # Exact integer transfer trace; coefficient arrays are in ascending order.
    one, zero = [1]+[0]*15, [0]*16
    A, B, C, D = one, zero, zero, one
    def step(v, w, edge):
        return [(v[i-1] if i else 0) - edge*w[i] for i in range(16)]
    for edge in e:
        A, B, C, D = step(A, C, edge), step(B, D, edge), A, B
    trace = [a+d for a, d in zip(A, D)]
    print("integer matching sums S_1..S_7:",
          [(-1)**j * trace[15-2*j] for j in range(1, 8)])
    assert [v % 7 for v in trace] == [0]*15 + [1]

    h = [1]
    for edge in e[:-1]:
        h.append(pow(edge*h[-1], -1, 7))
    scale = -e[-1]*h[-1] % 7
    tail = [-v*(pow(scale, -1, 7) if j % 2 == 0 else scale) % 7
            for j, v in enumerate(h)]
    word = h + tail
    print("increments, alternating continuously left first:", h, tail)

    # Rebuild vertices from (1), then independently check the cyclic vertex list.
    L, R = [0]*27, [0]*27
    vertices = []
    for j, inc in enumerate(word):
        side = j % 2
        moving, fixed = (L, R) if side == 0 else (R, L)
        moving[0] = (moving[0] + inc) % 7
        for i in range(2, 27):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            moving[i] = (rhs - fixed[i]) % 7
            if side == 0 and i == 2:
                L[1] = L[2]
        vertices.append((side, tuple(moving)))

    residuals = []
    for j, (side, v) in enumerate(vertices):
        other, w = vertices[(j+1) % 30]
        assert side != other
        l, r = (v, w) if side == 0 else (w, v)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 27):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            residuals.append((l[i] + r[i] - rhs) % 7)
    backtracks = sum(vertices[j] == vertices[j-2] for j in range(30))
    result = (not any(L), not any(R), len(set(vertices)), backtracks,
              len(residuals), sum(v != 0 for v in residuals))
    print("zero final L/R, distinct vertices, cyclic backtracks, checked/nonzero residuals:", result)
    assert result == (True, True, 30, 0, 750, 0)
```
