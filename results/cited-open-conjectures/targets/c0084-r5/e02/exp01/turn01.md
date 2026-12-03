```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

def search(n):
    # A window lists the signed images of e_1,...,e_n.
    p = (2,) + (1,) * (n - 1)
    ident = tuple(range(1, n + 1))
    T = ([(i, i, -1) for i in range(n)] +
         [(i, j, s) for i, j in combinations(range(n), 2) for s in (1, -1)])
    simple = [(i, i + 1, 1) for i in range(n - 1)] + [(n - 1, n - 1, -1)]

    def act(v, t):
        i, j, s = t
        r = list(v)
        r[i], r[j] = s * v[j], s * v[i]
        return tuple(r)

    def label(h):
        i, j, s = T[h]
        return ("flip" if i == j else "swap" if s == 1 else "neg-swap",
                i + 1, j + 1)

    def order(k):
        return k if k > 0 else 2 * n + 1 + k

    def length(g):
        return (sum(k < 0 for k in g) +
                sum(int(order(i) > order(j)) + int(order(i) > order(-j))
                    for i, j in combinations(g, 2)))

    def maxlift(v):
        cols = [(i + 1 if k > 0 else -i - 1) for i, k in enumerate(v)]
        head = next(c for c, k in zip(cols, v) if abs(k) == 2)
        return (head, *sorted((c for c in cols if c != head), key=order, reverse=True))

    points, ids, depth, parent = [p], {p: 0}, [0], [None]
    for v_id, v in enumerate(points):
        for s, t in enumerate(simple):
            y = act(v, t)
            if y not in ids:
                ids[y] = len(points)
                points.append(y)
                depth.append(depth[v_id] + 1)
                parent.append((v_id, s))
    N = len(points)
    assert N == n * 2**n
    rank = np.array(depth)
    offset = comb(n - 1, 2)
    ell = rank + offset
    lifts = list(map(maxlift, points))
    assert all(length(g) == ell[i] for i, g in enumerate(lifts))
    R = np.array([[ids[act(v, t)] for t in T] for v in points], dtype=np.intp)
    assert np.all((R == np.arange(N)[:, None]).sum(axis=1) == offset)
    assert all(len(set(row)) == 1 + n*n - offset for row in R)
    S = R[:, [T.index(t) for t in simple]].T

    # For a shortest coset word s*v', its subwords give down(v') union s*down(v').
    down = np.zeros((N, N), dtype=bool)
    down[0, 0] = True
    for v in range(1, N):
        prev, s = parent[v]
        down[v] = down[prev] | down[prev, S[s]]
    assert down[-1].all() and ell[-1] == n*n

    def word(seq):
        v = 0
        for s in reversed(seq):
            v = int(S[s - 1, v])
        return v

    def pk(k):
        return list(range(k, 0, -1))

    a = word([n] + pk(n - 3))
    b = word([n] + pk(n - 2))
    u = word([n-1, n, n-2, n-1, n] + pk(n - 2))

    def degrees(w):
        return down[w][R].sum(axis=1, dtype=np.int16)

    twindows = [act(ident, t) for t in T]

    def product(h, g):
        t = twindows[h]
        return tuple(t[k-1] if k > 0 else -t[-k-1] for k in g)

    ctl = degrees(u)
    assert down[u, b] and down[b, a]
    assert product(T.index(simple[n-3]), lifts[a]) == lifts[b]
    assert (ctl[a], ctl[b]) == (ell[u], ell[u]+1)
    print("B", n, "control (ell(w),d(x),d(y))",
          tuple(map(int, (ell[u], ctl[a], ctl[b]))), flush=True)

    def hasse(v):
        return ((down[v] & (rank == rank[v]-1)) |
                (down[:, v] & (rank == rank[v]+1)))

    ball = hasse(a)
    for v in np.flatnonzero(ball.copy()):
        ball |= hasse(v)
    ball[a] = True
    bases = [int(x) for x in np.flatnonzero(ball)]
    eligible = {}
    for x in bases:
        eligible[x] = []
        for h, yy in enumerate(R[x]):
            y = int(yy)
            if rank[y] > rank[x] and product(h, lifts[x]) == lifts[y]:
                assert down[y, x]
                eligible[x].append((h, y))

    tops = pairs = zero = 0
    hist, central = Counter(), Counter()
    best = None
    for w in range(N):
        xs = [x for x in bases if down[w, x]]
        if not xs:
            continue
        tops += 1
        pairs += len(xs)
        d = degrees(w)
        assert np.all(d[down[w]] >= ell[w]) and d[w] == ell[w]
        positive = down[w] & (d > ell[w])
        for x in xs:
            if d[x] != ell[w]:
                continue
            zero += 1
            witnesses = positive & down[:, x]
            has_witness = bool(witnesses.any())
            b_status = ("absent" if not down[w, b] else
                        "positive" if positive[b] else "zero")
            if x == a:
                central[b_status, has_witness] += 1
            if not has_witness:
                continue
            edges = [(h, y) for h, y in eligible[x] if down[w, y]]
            count = sum(int(positive[y]) for h, y in edges)
            hist[count] += 1
            key = (count, x != a, b_status == "positive", w == u, int(ell[w]), w, x)
            if best is None or key < best[0]:
                other = witnesses.copy()
                for _, y in edges:
                    other[y] = False
                z = int(np.flatnonzero(other if other.any() else witnesses)[0])
                best = (key, w, x, z, edges)

    print("cosets, bases, distinct tops, pairs, zero bases (with multiplicity):",
          N, len(bases), tops, pairs, zero)
    print("zero-with-witness pairs by number of positive literal eligible neighbors:",
          dict(sorted(hist.items())))
    print("at x=L(a), zero-base counts by (status of L(b), witness exists):",
          dict(sorted(central.items())))
    if best is not None:
        key, w, x, z, edges = best
        d = degrees(w)
        # Recount upward edges before maximality filtering, including noncovers.
        raw_up = sum(bool(down[w, R[x, h]]) and length(product(h, lifts[x])) > ell[x]
                     for h in range(n*n))
        assert raw_up == ell[w] - ell[x]
        print("minimum", key[0], "x,w,z maximal windows:", lifts[x], lifts[w], lifts[z])
        print("ell(w), d(x), d(z), unfiltered upward degree:",
              int(ell[w]), int(d[x]), int(d[z]), raw_up)
        print("all eligible (left label, actual tx window, d(tx)):",
              [(label(h), lifts[y], int(d[y])) for h, y in edges], flush=True)

for n in (6, 7, 8):
    search(n)
```
