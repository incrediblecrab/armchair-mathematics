```python
import time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

rng = np.random.default_rng(413902)
start = time.monotonic()
stats = Counter()
best = {}
seen = set()

def greedy(h, edges, order):
    B = np.zeros((h, h), dtype=np.int8)
    for e in order:
        i, j = edges[e]
        common = np.flatnonzero(B[i] & B[j])
        if not any(B[a, b] and B[a, c] and B[b, c]
                   for a, b, c in combinations(common, 3)):
            B[i, j] = B[j, i] = 1
    return B

def colorable(B, k):
    nbr = [set(np.flatnonzero(row)) for row in B]
    def visit(left, parts):
        if not left:
            return True
        i = max(left, key=lambda v: (
            sum(not nbr[v].isdisjoint(p) for p in parts), len(nbr[v]), -v))
        rest = left - {i}
        for p in parts:
            if nbr[i].isdisjoint(p):
                p.add(i)
                ok = visit(rest, parts)
                p.remove(i)
                if ok:
                    return True
        return len(parts) < k and visit(rest, parts + [{i}])
    return visit(set(range(len(B))), [])

def constraints(h, edges):
    index = {e: i for i, e in enumerate(edges)}
    rows, cols, bounds = [], [], []
    # The five-set rows are the exact feasibility condition. Larger-set
    # Turan rows strengthen the relaxation without changing feasible graphs.
    sizes = range(5, h + 1) if h <= 12 else sorted({5, h-2, h-1, h})
    for k in sizes:
        a, b = divmod(k, 4)
        limit = (k*k - b*(a+1)**2 - (4-b)*a*a)//2
        for S in combinations(range(h), k):
            ids = [index[e] for e in combinations(S, 2)]
            rows.extend([len(bounds)] * len(ids))
            cols.extend(ids)
            bounds.append(limit)
    A = coo_matrix((np.ones(len(rows)), (rows, cols)),
                   shape=(len(bounds), len(edges))).tocsc()
    return LinearConstraint(A, -np.inf, bounds)

def remember(label, lo, hi, obj):
    if label not in best or lo > best[label][0]:
        best[label] = (lo, hi, obj)

def audit(B, z, scale):
    t = np.rint(scale*z/max(z)).astype(np.int64)
    S = np.flatnonzero(t)
    B = B[np.ix_(S, S)]
    t = t[S]
    key = (tuple(map(int, t)), B.tobytes())
    if key in seen:
        return
    seen.add(key)
    G = nx.from_numpy_array(B)
    clique = max(nx.find_cliques(G), key=len)
    k = len(clique)
    assert k <= 4
    n = sum(int(a)**2 for a in t)
    L = t[:, None]*B*t
    cap = F((k-1)**2, k*k)
    groups = {}
    for i, row in enumerate(B):
        groups[row.tobytes()] = groups.get(row.tobytes(), 0) + int(t[i])**2
    balanced = len(groups) == k and len(set(groups.values())) == 1
    if balanced:
        lo = hi = cap
    else:
        vals, U = np.linalg.eigh(L.astype(float)/n)
        d = 10**8
        Li = L.astype(object)
        def gram(sign):
            R = np.rint(d * U * np.sqrt(np.maximum(sign*vals, 0))).astype(np.int64)
            R = R.astype(object)
            return R, R @ R.T
        R, Q = gram(1)
        dot = int((Li*Q).sum())
        norm2 = int((Q*Q).sum())
        lo = F(max(dot, 0)**2, n*n*norm2) if norm2 else F(0)
        _, N = gram(-1)
        residual = d*d*Li + n*N
        hi = F(int((residual*residual).sum()), d**4*n*n)
        assert lo <= hi
        if lo > cap:
            print("EXACT CROSSING", {"t": t.tolist(), "edges": list(G.edges),
                  "omega": k, "maximum_clique": clique, "n": n,
                  "Gram_factor": R.tolist(), "dot": dot, "norm2": norm2,
                  "integer_margin": k*k*dot**2-(k-1)**2*n*n*norm2}, flush=True)
            raise SystemExit
    stats["exact samples"] += 1
    stats["certified below or equal"] += int(hi <= cap)
    stats["unresolved"] += int(hi > cap)
    stats["balanced equality"] += int(balanced)
    if k != 4:
        return
    w = t.astype(object)**2
    density = F(int(w @ B.astype(object) @ w), n*n)
    D = F(3, 4) - density
    window = F(1, 1764) < D < F(3, 16)
    non4 = not colorable(B, 4)
    stats["omega4"] += 1
    stats["omega4 in window"] += int(window)
    stats["non4colorable in window"] += int(window and non4)
    obj = {"t": t.tolist(), "edges": list(G.edges), "n": n,
           "clique": clique, "D/n^2": str(D)}
    remember("all omega4", lo, hi, obj)
    if non4 and window:
        remember("non-4-colorable in window", lo, hi, obj)
        if nx.is_connected(nx.complement(G)) and min(w)*8*len(t) >= n:
            remember("also co-connected, each mass >= 1/(8h)", lo, hi, obj)

def run(h, starts):
    edges = list(combinations(range(h), 2))
    ii, jj = np.array(edges).T
    con = constraints(h, edges)
    for trial in range(starts):
        if time.monotonic()-start > 225:
            return
        for attempt in range(60):
            B = greedy(h, edges, rng.permutation(len(edges)))
            if trial % 4 == 0 or (not colorable(B, 4)
                                  and nx.is_connected(nx.complement(nx.from_numpy_array(B)))):
                break
        t0 = (np.ones(h) if trial % 3 == 0 else
              rng.integers(3 if trial % 3 == 1 else 1, 10, h).astype(float))
        z = t0/np.linalg.norm(t0)
        stats["starts h="+str(h)] += 1
        for step in range(9):
            audit(B, z, 256)
            C = B*np.outer(z, z)
            a, U = np.linalg.eigh(C)
            pos = np.maximum(a, 0)
            if pos @ pos > 9/16 + 1e-13:
                for scale in (10**4, 10**6, 10**8):
                    audit(B, z, scale)
            # Once the occupied core is complete multipartite it is already
            # excluded for every choice of weights, not just this iterate.
            S = np.flatnonzero(z > 0)
            H = B[np.ix_(S, S)]
            types = len({row.tobytes() for row in H})
            if types <= 4 and types == max(map(len, nx.find_cliques(nx.from_numpy_array(H)))):
                stats["multipartite exits"] += 1
                break
            X = (U*(pos/np.linalg.norm(pos))) @ U.T
            score = z[ii]*z[jj]*X[ii, jj]
            good = score > 0
            old = B.copy()
            old[ii[~good], jj[~good]] = old[jj[~good], ii[~good]] = 0
            options = [old]
            for perturb in (np.ones(len(edges)), rng.uniform(.8, 1.2, len(edges))):
                order = np.argsort(-score*perturb)
                options.append(greedy(h, edges, order[good[order]]))
            res = milp(-score/max(score), integrality=np.ones(len(edges)),
                       bounds=Bounds(np.zeros(len(edges)), good.astype(float)),
                       constraints=con, options={"time_limit": 1.2, "mip_rel_gap": 0.0})
            stats["MILP status "+str(res.status)] += 1
            if res.x is not None:
                T = np.zeros_like(B)
                T[ii, jj] = T[jj, ii] = (res.x > .5)
                assert all(len(q) <= 4 for q in nx.find_cliques(nx.from_numpy_array(T)))
                options.append(T)
            B = max(options, key=lambda T: score @ T[ii, jj])
            audit(B, z, 256)
            _, V = np.linalg.eigh(B*X)
            zn = np.abs(V[:, -1])
            zn /= np.linalg.norm(zn)
            stable = np.array_equal(old, B) and np.linalg.norm(zn-z) < 1e-9
            z = zn
            if stable:
                break
        audit(B, z, 256)
    print("finished order", h, "elapsed", round(time.monotonic()-start, 1), flush=True)

for h in (10, 12, 14, 16, 20):
    run(h, 6)
print("counts", dict(stats))
for label, (lo, hi, obj) in best.items():
    # Outward rounding of exact fractions, in units of 10^-12.
    print(label, "interval numerators / 10^12:",
          (lo*10**12).__floor__(), (hi*10**12).__ceil__(), obj)
```
