```python
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations

import networkx as nx
import numpy as np

# Continue with the 12-cell core that had the smallest certified
# (9/16 - s+/n²)/(D/n²) among the irreducible samples in turn 2.
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
B = nx.to_numpy_array(G, dtype=np.int64)
h = len(B)
assert h == 12 and max(map(len, nx.find_cliques(G))) == 4
stats = Counter()
examples = []
start = time.monotonic()

def upper_matrix(w):
    # For any PSD Y and nonnegative w:
    # s+(sqrt(W) B sqrt(W)) <= sum_ij w_i*w_j*(B_ij + Y_ij)^2.
    # Return an integer positive multiple of 16*(B+Y)^{entrywise 2} - 9J.
    d = 512
    r = np.sqrt(np.asarray(w, dtype=float))
    a, V = np.linalg.eigh(B * np.outer(r, r))
    if np.maximum(a, 0) @ np.maximum(a, 0) > (.5625 + 1e-12)*sum(w)**2:
        for scale in (10**5, 10**8, 10**11):
            t = np.rint(scale*r/max(r)).astype(np.int64).astype(object)
            n = sum(t*t)
            L = t[:, None]*B*t
            aa, U = np.linalg.eigh(L.astype(float)/n)
            R = np.rint(10**9*U*np.sqrt(np.maximum(aa, 0))).astype(np.int64).astype(object)
            Q = R @ R.T
            dot, norm = int((L*Q).sum()), int((Q*Q).sum())
            margin = 16*dot**2 - 9*n*n*norm
            if dot > 0 and margin > 0:
                occ = [i for i in range(h) if t[i]]
                omega = max(map(len, nx.find_cliques(G.subgraph(occ))))
                print("CROSSING", repr(nx.to_graph6_bytes(G, header=False).strip()),
                      t.tolist(), n, omega, R.tolist(), dot, norm, margin, flush=True)
                raise SystemExit
    R = np.zeros_like(V)
    nz = r > 0
    R[nz] = V[nz]*np.sqrt(np.maximum(-a, 0))/r[nz, None]
    R = np.rint(d*R).astype(np.int64).astype(object)
    H = d*d*B + R @ R.T
    T = 16*H**2 - 9*d**4
    if h*h*max(map(abs, T.flat)) < 2**61:
        T = T.astype(np.int64)
    return T

@lru_cache(None)
def on_support(mask):
    support = np.array([(mask >> i) & 1 for i in range(h)], dtype=np.int64)
    mats = [upper_matrix(support)]
    S = np.flatnonzero(support)
    rows = B[np.ix_(S, S)]
    parts = {}
    for i, row in zip(S, rows):
        parts.setdefault(row.tobytes(), []).append(i)
    p = list(parts.values())
    if len(p) == 4 and all(B[a[0], b[0]] for a, b in combinations(p, 2)):
        # Make the bound exact on the entire four-partite support at
        # balanced weights. Every outside vertex misses a whole part.
        c = np.full(h, -1, dtype=int)
        for j, part in enumerate(p):
            c[part] = j
        for i in np.flatnonzero(1-support):
            allowed = [j for j in range(4) if not B[i, p[j]].any()]
            assert allowed
            c[i] = min(allowed, key=lambda j: int(B[i, c == j].sum()))
        same = np.equal.outer(c, c)
        # Y_ij = [c_i=c_j] - 1/4 is PSD. Divide T by 8.
        mats.append(np.where(same, 5*B, B-1))
    return mats

def certify(groups):
    U = np.array([[int(i in group) for group in groups] for i in range(h)],
                 dtype=np.int64)
    masks = [sum(1 << i for i in group) for group in groups]
    pool = []
    def add(T):
        M = U.T @ T @ U
        pool.append((M, int(max(map(abs, M.flat)))))
    add(16*B-9)
    for k in (3, 2, 1):
        for sub in combinations(masks, k):
            for T in on_support(sum(sub)):
                add(T)

    todo = [(np.eye(3, dtype=np.int64), 0)]
    visited = 0
    while todo:
        V, depth = todo.pop()
        visited += 1
        denom = 1 << depth
        def passes(item):
            M, bound = item
            VV = V if bound*denom**2 < 2**62 else V.astype(object)
            return (VV @ M @ VV.T <= 0).all()
        # The three rows of V are rays for the per-cell mass vector.
        # Nonpositive mixed products certify the whole cone, not just
        # its endpoints or the barycenter.
        if not any(map(passes, reversed(pool))):
            add(upper_matrix(U @ V.sum(axis=0)))
            if not passes(pool[-1]):
                if depth == 15 or visited > 600:
                    return False, (depth, V.tolist())
                a, b, c = V
                ab, ac, bc = a+b, a+c, b+c
                for child in ((2*a, ab, ac), (ab, 2*b, bc),
                              (ac, bc, 2*c), (ab, bc, ac)):
                    todo.append((np.array(child), depth+1))
                continue
        stats["certified triangles"] += 1
        stats["greatest leaf depth"] = max(stats["greatest leaf depth"], depth)
    return True, None

# Cell 0 has arbitrary mass; partition the other 11 cells into two
# nonempty classes of arbitrary, independent masses. This also includes
# every two-level assignment to the whole core.
for mask in range(1, (1 << (h-1))-1, 2):
    if time.monotonic()-start > 235:
        break
    A = [i for i in range(1, h) if (mask >> (i-1)) & 1]
    D = [i for i in range(1, h) if i not in A]
    ok, detail = certify(([0], A, D))
    stats["assignments attempted"] += 1
    stats["assignments proved"] += int(ok)
    if not ok and len(examples) < 6:
        examples.append((mask, detail))
print("core graph6", repr(nx.to_graph6_bytes(G, header=False).strip()),
      "maximum clique", max(nx.find_cliques(G), key=len),
      "expected assignments", 2**(h-2)-1, "results", dict(stats),
      "unresolved examples", examples, "seconds", round(time.monotonic()-start, 1))
```
