```python
from itertools import combinations
from collections import Counter

F = range(25)  # i + 5*j encodes i + j*z, with z^2 = 2
def enc(i, j):
    return i % 5 + 5 * (j % 5)

add = [[enc(x % 5 + y % 5, x // 5 + y // 5) for y in F] for x in F]
neg = [enc(-(x % 5), -(x // 5)) for x in F]
mul = [[enc((x % 5)*(y % 5) + 2*(x // 5)*(y // 5),
            (x % 5)*(y // 5) + (x // 5)*(y % 5)) for y in F] for x in F]
pw = [[1]*25]
for e in range(1, 25):
    pw.append([mul[pw[-1][x]][x] for x in F])
assert pw[2][5] == 2 and pw[12][5] == 4

def stats(p, r, k):
    u = p[0]
    for x in F:
        u = add[u][mul[pw[r][x]][p[x]]]
    v = 0
    for x in F:
        v = add[v][mul[x][pw[k][add[p[x]][neg[u]]]]]
    return u, v

def selected(p, r, k):
    u, v = stats(p, r, k)
    return u == 0 and (v in (1, 5) or
                       (v == 0 and add[p[1]][neg[p[0]]] in (1, 5)))

def product(p, q):  # apply p first
    return tuple(q[i] for i in p)

T = {}
for i, j in combinations(F, 2):
    t = list(F)
    t[i], t[j] = t[j], t[i]
    T[i, j] = tuple(t)

slopes = sorted(set(pw[2][1:]))
aff = {(a, b): tuple(add[mul[a][x]][b] for x in F)
       for a in slopes for b in F}
assert len(aff) == len(T) == 300
params = [(r, k) for r in (1, 2, 3) for k in (7, 11)]
buckets = {}
for r, k in params:
    B = {g: [] for g in aff}
    for edge, t in T.items():
        u, v = stats(t, r, k)
        d = add[t[1]][neg[t[0]]]
        choices = [(a, neg[mul[a][u]]) for a in slopes
                   if (mul[pw[k][a]][v] if v else mul[a][d]) in (1, 5)]
        assert len(choices) == 1
        g = choices[0]
        center = product(t, aff[g])
        assert selected(center, r, k) and product(t, center) == aff[g]
        B[g].append(edge)
    buckets[r, k] = B
    print((r, k), "multiplicity: number of affine targets",
          sorted(Counter(map(len, B.values())).items()))

# Check the supplied compact certificates by direct evaluation on all 25 points.
for r, g, e, f in [(1, (4, 1), (1, 4), (1, 3)),
                    (2, (1, 0), (1, 4), (2, 3)),
                    (3, (4, 3), (1, 3), (3, 4))]:
    p, q = (product(T[s], aff[g]) for s in (e, f))
    assert p != q and product(T[e], p) == product(T[f], q) == aff[g]
    for k in (7, 11):
        assert selected(p, r, k) and selected(q, r, k)
        print("certificate", (r, k), "target (slope,offset)", g,
              "swaps", e, f, "center stats", stats(p, r, k), stats(q, r, k),
              "exact target multiplicity", len(buckets[r, k][g]))

# See if a single simple target is uncovered by every parameter.
gaps = [g for g in aff if all(not buckets[param][g] for param in params)]
if gaps:
    g = min(gaps, key=lambda g: (g[1] != 0, g[0] >= 5, g[1] >= 5, g))
    counts = [sum(selected(product(t, aff[g]), *param) for t in T.values())
              for param in params]
    assert counts == [0]*6
    print("common uncovered affine targets", len(gaps),
          "example (slope,offset)", g, "direct counts", counts)
```
