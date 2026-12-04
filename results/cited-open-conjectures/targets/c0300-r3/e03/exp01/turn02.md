```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
import base64, zlib
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

archive = ("eJxNzDEKgDAQAMHeT+1dEINIOIJF7C7+wPj/whAtbLaYYq2lwGZEQQn0GmGylizO"
           "StGhuPirrJwUl64Chb+a/vWqdmBd2fshf9+7MjQjEqmoszxLtiRD")
codes = zlib.decompress(base64.b64decode(archive)).splitlines()
reference = [nx.from_graph6_bytes(code) for code in codes]

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i, j) for i, row in enumerate(A)
                     for j in range(i) if row >> j & 1)
    return G

def signature(A):
    ns = [[j for j in range(len(A)) if row >> j & 1] for row in A]
    c = [len(t) for t in ns]
    for _ in range(4):
        c = [hash((c[i], tuple(sorted(c[j] for j in t)))) for i, t in enumerate(ns)]
    return tuple(sorted(c))

def alpha_function(A):
    @cache
    def f(M):
        if not M:
            return 0
        b = M & -M
        T = M ^ b
        return max(f(T), 1 + f(T & ~A[b.bit_length()-1]))
    return f

# Independent audit of the pruning: use a cutoff only AFTER exhaustively
# establishing emptiness there. Larger orders are excluded by vertex deletion.
empty_at = {}
@cache
def census(n, a, m):
    if (a < 0 or m < 0 or m > min(n*(n-1)//2, 3*n//2) or
        n-m > a or n > 4*a or (a in empty_at and n >= empty_at[a])):
        return ()
    if n == 0:
        return ((),)
    found, buckets = [], defaultdict(list)
    for d in range(min(3, a, n-1, 2*m//n)+1):
        r = n-d-1
        full = (1 << r)-1
        lo = max(0, d-1)
        for L in range(d*lo, 2*d+1):
            for R in census(r, a-1, m-d-L):
                deg = [x.bit_count() for x in R]
                if sum(max(0, d-x) for x in deg) > L or sum(3-x for x in deg) < L:
                    continue
                ports = [i for i in range(r) if deg[i] < 3]
                options = [sum(1 << i for i in t)
                           for k in range(lo, 3) for t in combinations(ports, k)
                           if k < 2 or not (R[t[0]] >> t[1] & 1)]
                f = alpha_function(R)
                for links in combinations_with_replacement(options, d):
                    if sum(x.bit_count() for x in links) != L:
                        continue
                    if any(not d <= deg[i]+sum((x >> i) & 1 for x in links) <= 3
                           for i in range(r)):
                        continue
                    if any(f(full & ~(x | y)) > a-2 for x, y in combinations(links, 2)):
                        continue
                    if d == 3 and f(full & ~(links[0] | links[1] | links[2])) > a-3:
                        continue
                    A = list(R) + [x | (1 << (n-1)) for x in links]
                    A.append(((1 << d)-1) << r)
                    for j, x in enumerate(links, r):
                        while x:
                            b = x & -x
                            A[b.bit_length()-1] |= 1 << j
                            x ^= b
                    A = tuple(A)
                    key, G = signature(A), graph(A)
                    if any(nx.is_isomorphic(G, Q) for Q in buckets[key]):
                        continue
                    buckets[key].append(G)
                    if nx.check_planarity(G)[0]:
                        found.append(A)
                f.cache_clear()
    return tuple(found)

for a, n in enumerate((1, 3, 6, 9, 11, 14)):
    count = sum(len(census(n, a, m)) for m in range(3*n//2+1))
    print("order", n, "alpha <=", a, "planar subcubic triangle-free classes:", count, flush=True)
    assert count == 0
    empty_at[a] = n

matches = []
for m in range(15, 25):
    for A in census(16, 6, m):
        G = graph(A)
        if nx.is_connected(G):
            ids = [i for i, Q in enumerate(reference) if nx.is_isomorphic(G, Q)]
            assert len(ids) == 1
            matches.extend(ids)
assert sorted(matches) == list(range(len(reference)))
print("Theorem-independent census agrees with all", len(matches), "archive entries.", flush=True)

# Seek a single short exact witness per core for *all* its planar neighborhoods.
for code, G in zip(codes, reference):
    masks = [0]
    for v in range(16):
        N = sum(1 << j for j in G[v])
        masks += [s | (1 << v) for s in masks if not s & N]
    assert max(map(int.bit_count, masks)) == 6
    M = [s for s in masks if s.bit_count() == 6]
    ports = [i for i in G if G.degree(i) <= 2]
    allowed = []
    for k in (1, 2, 3):
        for S in combinations(ports, k):
            if any(G.has_edge(i, j) for i, j in combinations(S, 2)):
                continue
            F = G.copy()
            F.add_edges_from((16, i) for i in S)
            if nx.check_planarity(F)[0]:
                allowed.append(S)
    pairs = [S for S in allowed if len(S) == 2]
    assert all(len(S) <= 2 for S in allowed)
    rows = [[1]*len(M)] + [[(s >> i) & 1 for s in M] for i in range(16)]
    targets = [8]+[3]*16
    for u, v in pairs:
        middle = next(((x, y) for x in G[u] for y in G[v] if G.has_edge(x, y)), None)
        assert middle is not None
        print("pair", (u, v), "middle edge", middle,
              "(both ports selected implies both middle vertices absent)")
        rows.append([int(not s & ((1 << u) | (1 << v))) for s in M])
        targets.append(4)
    B = np.array(rows, dtype=int)
    print("graph6", code.decode(), "edges", G.number_of_edges(), "maximum sets", len(M),
          "planar labeled S by size", dict(Counter(map(len, allowed))), flush=True)
    for scale in (1, 2, 3, 4):
        b = np.array(targets)*scale
        sol = milp(np.zeros(len(M)), integrality=np.ones(len(M)),
                   bounds=Bounds(0, 3*scale), constraints=LinearConstraint(B, b, b),
                   options={"time_limit": 5})
        if sol.x is None:
            continue
        x = np.rint(sol.x).astype(int)
        assert min(x) >= 0 and np.array_equal(B @ x, b)
        witness = sorted(s for s, t in zip(M, x) for _ in range(int(t)))
        print("uniform certificate, denominator", len(witness), "masks", witness, flush=True)
        break
    else:
        print("No compressed witness recovered; first run's rational certificates still apply.")
```
