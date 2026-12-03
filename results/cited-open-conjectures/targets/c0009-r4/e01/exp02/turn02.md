```python
from itertools import combinations, permutations, product, accumulate
from collections import Counter
import numpy as np

def compositions(n, m):
    for cuts in combinations(range(1, n), m-1):
        yield tuple(y-x for x, y in zip((0,)+cuts, cuts+(n,)))

def clique(w, k):
    ww = w+w
    return max(sum(ww[i:i+k]) for i in range(len(w)))

def orbit(w):
    return {v[i:]+v[:i] for v in (w, w[::-1]) for i in range(len(w))}

def search(k, a, n, orders, width_reps):
    m = 3*k-1
    d = np.abs(np.arange(m)[:, None] - np.arange(m))
    red = np.minimum(d, m-d) < k
    hist = Counter()
    best = n+1
    for widths in width_reps:
        w = np.array(widths)
        for start in range(0, len(orders), 1024):
            p = orders[start:start+1024]
            rows = np.arange(len(p))[:, None]
            cuts = w[p].cumsum(axis=1)[:, :-1]
            marks = np.zeros((len(p), n), dtype=np.uint8)
            marks[rows, cuts] = 1
            z = p[rows, marks.cumsum(axis=1)]

            # L and R require the first vertex to be the left and right
            # endpoint, respectively; the opposite endpoint may be skipped.
            L = np.ones_like(z, dtype=np.uint8)
            R = L.copy()
            bl, br = L[:, 0].copy(), R[:, 0].copy()
            for gap in range(1, n):
                edge = red[z[:, :-gap], z[:, gap:]]
                l, r = L[:, :-1], R[:, 1:]
                L = np.maximum(l, (r+1)*edge)
                R = np.maximum(r, (l+1)*edge)
                np.maximum(bl, L.max(axis=1), out=bl)
                np.maximum(br, R.max(axis=1), out=br)
            if k == 4:
                assert np.array_equal(bl, br)
            h = np.maximum(bl, br)
            for v, c in zip(*np.unique(h, return_counts=True)):
                hist[int(v)] += int(c)
            t = int(h.argmin())
            if h[t] < best:
                best = int(h[t])
                record = (tuple(map(int, p[t])), tuple(map(int, w[p[t]])),
                          int(bl[t]), int(br[t]), tuple(map(int, z[t])))
            if best < a:
                break
        if best < a:
            break

    p, w, bl, br, z = record
    zig = [i//2 if i%2 == 0 else a-1-i//2 for i in range(a)]
    counts = [0, 0]
    for v in combinations(z, a):  # duplicate labels still represent distinct host subsets
        for direction, path in enumerate((zig,)):
            if all(red[v[x], v[y]] for x, y in zip(path, path[1:])):
                counts[0] += 1
            if all(red[v[a-1-x], v[a-1-y]] for x, y in zip(path, path[1:])):
                counts[1] += 1
    triangles = sum(not (red[x,y] or red[x,t] or red[y,t])
                    for x,y,t in combinations(z, 3))
    assert (counts[0] > 0, counts[1] > 0) == (bl >= a, br >= a)
    assert triangles == 0
    print((k,a,n), "tested", sum(hist.values()), "histogram", sorted(hist.items()),
          "\nbest host order", p, "host widths", w, "maxima", (bl,br),
          "direct red image counts", counts, "blue triangles", triangles, flush=True)
    return best < a

def run():
    # The unique fixed label is 0; fix the sign of the first label by negation.
    symmetric_orders = []
    for perm in permutations(range(1,6)):
        for s in product((1,-1), repeat=4):
            left = tuple(x*y % 11 for x,y in zip(perm, (1,)+s))
            symmetric_orders.append(left + (0,) + tuple(-x % 11 for x in left[::-1]))
    symmetric_w = []
    for center in range(2, 13, 2):
        for half in compositions((22-center)//2, 5):
            w = (center,)+half+half[::-1]
            if clique(w, 4) < 10:
                symmetric_w.append(w)
    print("k=4 symmetric: admissible widths", len(symmetric_w),
          "orders per width", len(symmetric_orders), flush=True)
    if search(4, 10, 22, np.array(symmetric_orders), symmetric_w):
        return

    # All positive widths, not just the balanced multiset. Quotient widths
    # by cyclic label isometries, and orders independently by host reversal.
    orders = np.array([p for p in permutations(range(8)) if p[0] < p[-1]],
                      dtype=np.int16)
    for a,n in ((9,20), (10,22)):
        admissible = [w for w in compositions(n, 8) if clique(w, 3) < a]
        reps = [w for w in admissible if w == min(orbit(w))]
        print((3,a,n), "admissible labeled widths", len(admissible),
              "dihedral width representatives", len(reps),
              "host orders per representative", len(orders), flush=True)
        if search(3, a, n, orders, reps):
            return
run()
```
