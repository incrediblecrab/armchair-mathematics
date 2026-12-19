```python
from collections import Counter, defaultdict
from functools import cache
from math import gcd

N = 300
roots = ((1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2))

def mul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

mirrors = []
for p, r in roots:
    d = p*p - 3*p*r + 3*r*r
    assert (2*p-3*r) % d == (-3*p+6*r) % d == 0
    i, j = (2*p-3*r)//d, (-3*p+6*r)//d
    assert p*i+r*j == 2 and gcd(i, j) == 1
    assert (j, -i) in roots or (-j, i) in roots
    mirrors.append((p, r, i, j, (1-i*p, -i*r, -j*p, 1-j*r)))

# (a,b,c,d,F) represents t_{n(a,b)+(c,d)} F in fundamental coweight coordinates.
@cache
def inversions(F):
    a, b, c, d = F
    images = [(p*a+r*c, p*b+r*d) for p, r in roots]
    assert all(v in roots or (-v[0], -v[1]) in roots for v in images)
    return tuple(int(v not in roots) for v in images)

@cache
def length(v):
    a, b, c, d, F = v
    slope = const = 0
    for (p, r), inv in zip(roots, inversions(F)):
        A, B = p*a+r*b, p*c+r*d-inv
        assert abs(B) <= 145 and (not A or N*abs(A) > abs(B))
        slope += abs(A)
        const += B if A > 0 else -B if A < 0 else abs(B)
    assert slope == 10
    return N*slope + const

U = (-1, 0, 0, 0, (-1, 0, 0, -1))
L = length(U)
assert L == 3006
layers = [{U}]
covers_up = defaultdict(set)
for depth in range(1, 9):
    layer = set()
    for v in layers[-1]:
        a, b, c, d, F = v
        for p, r, i, j, S in mirrors:
            G = mul(S, F)
            A, B = p*a+r*b, p*c+r*d
            # Starting at the two mirror levels 0 and <beta,mu>.
            endpoints = ((a-A*i, b-A*j, c-B*i, d-B*j), (a, b, c, d))
            for aa, bb, cc, dd in endpoints:
                for delta in range(-6, 7):
                    y = (aa, bb, cc+delta*i, dd+delta*j, G)
                    if length(y) == L-depth:
                        layer.add(y)
                        covers_up[y].add(v)
    layers.append(layer)

dep = {v: k for k, layer in enumerate(layers) for v in layer}
assert len({(N*a+c, N*b+d, F) for a,b,c,d,F in dep}) == len(dep)
print("parent length, layer sizes:", L, list(map(len, layers)))

# Two translations are on the same coroot line iff their determinant
# with the primitive coroot vanishes. Keep slope and intercept separately.
index = defaultdict(list)
for v in dep:
    a, b, c, d, F = v
    for m, (_, _, i, j, _) in enumerate(mirrors):
        A, B = j*a-i*b, j*c-i*d
        assert abs(B) <= 144
        index[m, F, A, B].append(v)

up = {}
for v in dep:
    a, b, c, d, F = v
    neighbors = set()
    for m, (_, _, i, j, S) in enumerate(mirrors):
        for y in index.get((m, mul(S, F), j*a-i*b, j*c-i*d), ()):
            if dep[y] < dep[v]:
                neighbors.add(y)
    up[v] = sorted(neighbors)
    assert {y for y in neighbors if dep[y] == dep[v]-1} == covers_up[v]
    diamonds = Counter(z for y in covers_up[v] for z in covers_up[y])
    assert all(count == 2 for count in diamonds.values())

def label(v, y):
    a, b, c, d, F = v
    e, f, g, h, G = y
    for p, r, i, j, S in mirrors:
        if mul(S, F) != G:
            continue
        def level(a, b, e, f):
            z = p*a+r*b
            dx, dy = e-a+z*i, f-b+z*j
            k = dx//i if i else dy//j
            assert (dx, dy) == (k*i, k*j)
            return k
        return ((p, r), (level(a, b, e, f), level(c, d, g, h)))
    raise AssertionError("not a reflection edge")

print("columns: pairs, zero bases, zero with positive above, detected by cover,"
      " detected only by longer edge, undetected")
totals = defaultdict(Counter)
jumps = Counter()
examples = {}
for w in sorted(layers[1]):
    q, positive_above = {w: 0}, {w: False}
    counts = defaultdict(Counter)
    for k in range(2, 9):
        h = k-1
        for x in sorted(layers[k]):
            cv = sorted(y for y in covers_up[x] if y in q)
            if not cv:
                continue
            star = [y for y in up[x] if y in q]
            q[x] = len(star)-h
            assert q[x] >= 0 and (h > 2 or q[x] == 0)
            positive_above[x] = q[x] > 0 or any(positive_above[y] for y in cv)
            if h < 5:
                continue
            zero = q[x] == 0
            relevant = zero and positive_above[x]
            good = [y for y in star if q[y] > 0]
            cover = relevant and any(q[y] > 0 for y in cv)
            long_only = relevant and not cover and bool(good)
            fail = relevant and not good
            row = (1, zero, relevant, cover, long_only, fail)
            for col, value in enumerate(row):
                counts[h][col] += int(value)
                totals[h][col] += int(value)
            if relevant and good:
                jumps[h, min(k-dep[y] for y in good)] += 1
            status = "COUNTEREXAMPLE" if fail else "long-edge near miss" if long_only else None
            if status and status not in examples:
                chain = [x]
                while q[chain[-1]] == 0:
                    chain.append(min(y for y in covers_up[chain[-1]]
                                     if y in q and positive_above[y]))
                examples[status] = (
                    w, x, [(v, q[v]) for v in chain],
                    sorted((k-dep[y], *label(x, y), q[y]) for y in star))
    print("coatom", w, "rows h=5,6,7:",
          [tuple(counts[h][i] for i in range(6)) for h in (5,6,7)])

print("total rows:", {h: tuple(totals[h][i] for i in range(6)) for h in (5,6,7)})
print("shortest detecting jump counts (height,jump):", dict(sorted(jumps.items())))
for status, (w, x, chain, star) in examples.items():
    print(status, "w =", w, "x =", x, "positive cover-chain (vertex,q) =", chain)
    print("complete star (jump,beta,(mirror-level slope,intercept),target q):", star)
```
