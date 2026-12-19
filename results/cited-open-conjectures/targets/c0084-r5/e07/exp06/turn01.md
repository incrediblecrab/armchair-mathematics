```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import gcd

S = "0134ab"
J = "0134"
n = len(S)
adj = tuple(tuple(j for j in range(n) if (i < 4) != (j < 4)) for i in range(n))
zero = (0,) * n

# c = rho - g^{-1}rho in simple-root coordinates; rho is regular.
def step(c, i):
    v = 1 + sum(c[j] for j in adj[i]) - c[i]
    return c[:i] + (v,) + c[i+1:]

def demazure(text):
    c, word = zero, ""
    for s in text:
        i = S.index(s)
        d = step(c, i)
        if d[i] > c[i]:
            c, word = d, word + s
    return c, word

@lru_cache(None)
def real_root(b):
    if sum(b) == 1:
        return True
    pairs = [2*b[i] - sum(b[j] for j in adj[i]) for i in range(n)]
    if sum(a*p for a, p in zip(b, pairs)) != 2:
        return False
    for i, p in enumerate(pairs):
        if p > 0:
            if b[i] < p:
                return False
            return real_root(b[:i] + (b[i]-p,) + b[i+1:])
    return False

# Independent edge test on inverse-orbit points, not using word deletions.
def reflection_edge(c, d):
    delta = tuple(v-u for u, v in zip(c, d))
    k = reduce(gcd, delta, 0)
    if not k or min(delta) < 0 < max(delta):
        return False
    if min(delta) < 0:
        k = -k
    b = tuple(v//k for v in delta)
    if not real_root(b):
        return False
    return sum(b[i]*(1 - 2*c[i] + sum(c[j] for j in adj[i]))
               for i in range(n)) == k

def test(topword):
    top, red = demazure(topword)
    L = len(red)
    pts, ids, words = [zero], {zero: 0}, [""]
    parents, last = [-1], [-1]
    for s in red:
        i = S.index(s)
        for h in range(len(pts)):
            d = step(pts[h], i)
            if d not in ids:
                assert d[i] > pts[h][i]
                ids[d] = len(pts)
                pts.append(d)
                words.append(words[h] + s)
                parents.append(h)
                last.append(i)

    N = len(pts)
    R = [[ids.get(step(c, i), -1) for c in pts] for i in range(n)]
    x = ids[demazure(J)[0]]
    assert all(step(top, i)[i] < top[i] for i in range(4))
    down, degree, upx = [()], [0]*N, []
    for h in range(1, N):
        p, i = parents[h], last[h]
        # Deletions of p*s_i: delete the last letter, or append s_i
        # to an ordinary (possibly nonreduced) deletion product of p.
        ds = (p,) + tuple(R[i][v] for v in down[p])
        assert -1 not in ds and len(set(ds)) == len(ds) == len(words[h])
        down.append(ds)
        degree[h] += len(ds)
        for v in ds:
            degree[v] += 1
        if x in ds:
            upx.append(h)

    assert min(degree) == degree[ids[top]] == L
    assert degree[x] == len(J) + len(upx)
    q = degree[x] - L
    if q:
        return q, None

    # x <= v iff a reduced word contains all four commuting leaves.
    above = [h for h, s in enumerate(words) if all(j in s for j in J)]
    positives = [h for h in above if degree[h] > L]
    eligible = [h for h in upx if all(step(pts[h], i)[i] < pts[h][i]
                                        for i in range(4))]
    survivors = [h for h in eligible if degree[h] > L]
    witness = min(positives, key=lambda h: len(words[h])) if positives else None
    for h in {x, *survivors, *([] if witness is None else [witness])}:
        assert sum(reflection_edge(pts[h], d) for d in pts) == degree[h]
    return 0, dict(red=red, L=L, interval=N, base_degree=degree[x],
                   positive_vertices_above=len(positives),
                   witness=None if witness is None else (words[witness], degree[witness]),
                   upward=len(upx), positive_upward=sum(degree[h]>L for h in upx),
                   eligible=[(words[h], degree[h]) for h in eligible],
                   positive_eligible=len(survivors))

def main():
    control = test("30a4a30a" + J)
    assert control[0] == 0 and control[1]["L"] == 12
    assert (control[1]["positive_upward"], control[1]["positive_eligible"]) == (8, 1)
    print("seed control:", control[1], flush=True)

    tops = {}
    for p, q, r in product(("a", "b", "ab"), repeat=3):
        raw = "ab30" + p + "4" + q + "30" + r + J
        tops.setdefault(demazure(raw)[0], []).append((p, q, r, raw))
    hist = Counter()
    for inputs in tops.values():
        q, detail = test(inputs[0][-1])
        hist[q] += 1
        print("replacements", [v[:3] for v in inputs], "q_base", q,
              "" if detail is None else detail, flush=True)
    print("distinct tops", len(tops), "base-defect histogram", sorted(hist.items()))

main()
```
