```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np

S = 10**6  # All printed spectral endpoints are integers in units of 1/S.

def adjacency(m, edges):
    a = [[] for _ in range(m)]
    for u, v in edges:
        a[u].append(v)
        a[v].append(u)
    return a

def core_key(m, edges):
    a = adjacency(m, edges)
    def rooted(v, p):
        return "(" + "".join(sorted(rooted(u, v) for u in a[v] if u != p)) + ")"
    return min(rooted(v, -1) for v in range(m))

def bfs_parents(m, edges):
    a = adjacency(m, edges)
    order = [0]
    index = {0: 0}
    p = [-1]
    for v in order:
        for u in a[v]:
            if u not in index:
                index[u] = len(order)
                p.append(index[v])
                order.append(u)
    return p

def subdivide(p, placement):
    # An occurrence of j subdivides core edge (p[j], j).
    q = [-1]
    image = [0]
    for j in range(1, len(p)):
        parent = image[p[j]]
        for _ in range(placement.count(j)):
            q.append(parent)
            parent = len(q) - 1
        q.append(parent)
        image.append(len(q) - 1)
    return q

def distance(p):
    n = len(p)
    d = np.zeros((n, n), dtype=np.int64)
    for j in range(1, n):
        d[j, :j] = d[p[j], :j] + 1
        d[:j, j] = d[j, :j]
    return d

def perron_box(d):
    # Collatz-Wielandt with x = D^k 1. Object arithmetic uses Python integers.
    a = d.astype(object)
    x = np.ones(len(d), dtype=object)
    for _ in range(180):
        y = a @ x
        lo = int(min((S*y) // x))
        hi = int(max((S*y + x - 1) // x))
        if hi - lo <= 2:
            return lo, hi
        x = y
    raise ArithmeticError("Perron interval failed to contract")

def cut_sums(p, k, r):
    # s is the side below the child, excluding subdivisions on its parent edge.
    # An edge with k insertions contributes cuts of sizes s,...,s+k.
    m = len(p)
    n = m + r
    side = np.ones_like(k)
    w = np.zeros(len(k), dtype=np.int64)
    for j in range(m-1, 0, -1):
        s, a = side[:, j], k[:, j]
        for h in range(r+1):
            w += (a >= h) * (s+h) * (n-s-h)
        side[:, p[j]] += s+a
    assert np.all(side[:, 0] == n)
    return w

def exact_root(d):
    import sympy as sp
    f = sp.Matrix(d.tolist()).charpoly().as_poly()
    return f, f.real_roots()[-1]

generation = [((0, 1), (0, 2), (0, 3))]
cores = {}
for m in range(4, 23, 2):
    if m >= 8:
        cores[m] = [bfs_parents(m, e) for e in generation]
    if m < 22:
        nxt = {}
        for e in generation:
            for i, (u, v) in enumerate(e):
                f = e[:i] + e[i+1:] + ((u, m), (m, v), (m, m+1))
                nxt.setdefault(core_key(m+2, f), f)
        generation = list(nxt.values())

print("core orders and unlabelled counts:", [(m, len(c)) for m, c in cores.items()])
print("scale", S)
print("n placements W_survivors C_lo C_hi class_min_lo class_min_hi gap_lo gap_hi", flush=True)
closest = None
for m, core_list in cores.items():
    for r in (2, 3):
        n = m+r
        if n <= 10:
            continue
        cp = [-1] + [0 if j <= 3 else 1+(j-4)//2 for j in range(1, n)]
        dc = distance(cp)
        clo, chi = perron_box(dc)
        placements = list(combinations_with_replacement(range(1, m), r))
        k = np.zeros((len(placements), m), dtype=np.int64)
        for i, js in enumerate(placements):
            for j in js:
                k[i, j] += 1
        cases = []
        for b, p in enumerate(core_list):
            cases.extend((int(w), b, i) for i, w in enumerate(cut_sums(p, k, r)))
        assert len(cases) == len(core_list)*comb(m+r-2, r)
        cases.sort()
        survivors = sum(2*w*S <= n*chi for w, _, _ in cases)

        # Also bound the class minimum, even if the Wiener test excludes every case.
        best_hi = best_lo = witness = None
        croot = None
        for w, b, i in cases:
            threshold = None if best_hi is None else max(chi, best_hi)
            if threshold is not None and 2*w*S > n*threshold:
                break
            p, js = core_list[b], placements[i]
            q = subdivide(p, js)
            d = distance(q)
            assert int(d.sum()) == 2*w
            x = d.sum(axis=1)
            if threshold is not None and S*int(x @ (d @ x)) > threshold*int(x @ x):
                continue
            lo, hi = perron_box(d)
            best_lo = lo if best_lo is None else min(best_lo, lo)
            if best_hi is None or hi < best_hi:
                best_hi = hi
                witness = (list(enumerate(p))[1:], js, (lo, hi))
            if hi < clo:
                print("HIT: n, core parents, subdivided child indices, T box, C box:",
                      n, p, js, (lo, hi), (clo, chi), flush=True)
            elif lo <= chi:
                if croot is None:
                    croot = exact_root(dc)
                f, alpha = exact_root(d)
                g, beta = croot
                sign = -1 if alpha < beta else 1 if alpha > beta else 0
                print("ROOT COMPARISON: n, core parents, placement, sign(T-C), "
                      "charpoly T, charpoly C:", n, p, js, sign,
                      f.all_coeffs(), g.all_coeffs(), flush=True)

        gap = (best_lo-chi, best_hi-clo)
        print(n, len(cases), survivors, clo, chi, best_lo, best_hi, *gap, flush=True)
        if closest is None or gap[1] < closest[0]:
            closest = (gap[1], n, gap, witness, (clo, chi))

print("smallest upper gap: upper_gap, n, gap_box, "
      "(core (child,parent) pairs, subdivided child indices, T_box), C_box:")
print(closest)
```
