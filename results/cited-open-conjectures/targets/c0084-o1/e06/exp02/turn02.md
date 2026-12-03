```python
from collections import Counter
from functools import cache

A = "012"
N = 14
levels = [[""]]
for _ in range(N):
    levels.append([v + c for v in levels[-1] for c in A if not v.endswith(c)])
words = [v for level in levels for v in level]
idx = {v: i for i, v in enumerate(words)}
rank = list(map(len, words))
append = [[idx.get(v + c, -1) for v in words] for c in A]

def normalize(v):
    ren = dict(zip(dict.fromkeys(v), A))
    return "".join(ren[c] for c in v)

def ideal(w):
    I = {0}
    for c in w:
        step = append[int(c)]
        I.update([step[y] for y in I if step[y] >= 0])
    return I

down, covers = [], []
for v in words:
    ds = []
    for i in range(len(v)):
        a, b = i, i + 1
        while a and b < len(v) and v[a - 1] == v[b]:
            a -= 1
            b += 1
        ds.append(idx[v[:a] + v[b:]])
    assert len(set(ds)) == len(v)
    down.append(ds)
    covers.append([u for u in ds if rank[u] == len(v) - 1])

@cache
def two_below(z):
    # Independent of the first run's two-cover paths: retain precisely
    # the distinct reduced subsequences obtained by omitting two positions.
    v = words[z]
    return tuple(sorted({u for j in range(len(v)) for i in range(j)
                         if (u := idx.get(v[:i] + v[i+1:j] + v[j+1:])) is not None}))

def reflection_pair(y, x):
    s = []
    for c in words[y] + words[x][::-1]:
        if s and s[-1] == c:
            s.pop()
        else:
            s.append(c)
    return len(s) % 2 == 1 and s == s[::-1]

tot = Counter()
minima = Counter()
best = None
best_record = None
for n in range(2, N + 1):
    for w in levels[n]:
        if w == w[::-1] or w != normalize(w) or w > normalize(w[::-1]):
            continue
        I = ideal(w)
        d, C = rank.copy(), [0] * len(rank)
        for y in I:
            for u in down[y]:
                d[u] += 1
            for u in covers[y]:
                C[u] += 1
        tot["tops"] += 1
        tot["vertices"] += len(I)
        for z in I:
            if d[z] <= n or C[z] > n - rank[z]:
                continue
            tot["selected_z"] += 1
            if rank[z] < 2:
                continue
            X = two_below(z)
            assert X
            tot["z_with_two_below"] += 1
            tot["rank_two_triples_examined"] += len(X)
            x = min(X, key=d.__getitem__)
            m = d[x] - n
            minima[m] += 1
            if m < d[z] - n:
                tot["z_where_min_qx_below_qz"] += 1
            if m == 0:
                tot["zero_start_triples"] += sum(d[u] == n for u in X)
            key = (m, int(x == 0), n, rank[x], w, z, x)
            if best is None or key < best:
                best = key
                best_record = w, x, z, d[x], d[z], C[z]

print("Totals:", dict(tot), "zero-start triples:", tot["zero_start_triples"])
print("Histogram of min q_w(x) per selected (w,z) with rank(z)>=2:",
      sorted(minima.items()))
assert (tot["tops"], tot["vertices"], tot["selected_z"]) == (4159, 2418662, 515410)

w, x, z, dx, dz, cz = best_record
I = ideal(w)
def certificate(y):
    return sum(reflection_pair(y, v) for v in I)
def up_star(y):
    return [(words[v], certificate(v)) for v in sorted(I)
            if rank[v] > rank[y] and reflection_pair(v, y)]
sx, sz = up_star(x), up_star(z)
assert (certificate(x), certificate(z), certificate(idx[w])) == (dx, dz, len(w))
assert len(sx) + rank[x] == dx and len(sz) + rank[z] == dz
assert sum(len(v) == rank[z] + 1 for v, _ in sz) == cz
print("Smallest minimum-defect example, preferring nonempty x:",
      dict(w=w, x=words[x] or "e", z=words[z], d_w=(len(w), dx, dz),
           z_upper_covers=cz, x_up_star=sx, z_up_star=sz))
```
