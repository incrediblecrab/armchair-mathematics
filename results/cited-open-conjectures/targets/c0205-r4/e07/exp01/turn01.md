```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import comb, factorial, prod
import hashlib
import os
import shutil
import tempfile
import time
import networkx as nx
import numpy as np

start = time.monotonic()
work = tempfile.mkdtemp(prefix="heavy13-", dir=".")
profiles = []
for r, p, q in [(0, 4, 9), (0, 5, 8), (0, 6, 7), (1, 5, 7), (1, 6, 6)]:
    for light in range(3-r, 13-3*r-q):
        for h in range(q+4*r+light, 13+r):
            profiles.append((r, p, q, light, h))
assert len(profiles) == 14

# Independent labeled count: choose the tree containing a specified left label.
@cache
def trees(a, b):
    if a+b == 1:
        return 1
    return a**(b-1)*b**(a-1) if a and b else 0

@cache
def labeled(a, b, c):
    if not a:
        return int(c == b)
    if c < 1 or c > a+b:
        return 0
    if c == 1:
        return trees(a, b)
    return sum(comb(a-1, i-1)*comb(b, j)*trees(i, j)*labeled(a-i, b-j, c-1)
               for i in range(1, a+1) for j in range(b+1) if i+j <= a+b-c+1)

ids = {}
def node(color, children):
    key = (color, tuple(sorted(children)))
    return ids.setdefault(key, len(ids)+1)

def rootcode(g, color, v, parent=-1):
    return node(color[v], (rootcode(g, color, w, v) for w in g[v] if w != parent))

def rootaut(g, roots, v, parent=-1):
    children = [w for w in g[v] if w != parent]
    types = [rootcode(g, roots, w, v) for w in children]
    return prod(factorial(k) for k in Counter(types).values()) * prod(
        rootaut(g, roots, w, v) for w in children)

# T contains each side-preserving isomorphism type of connected component once.
T = []
by_size = defaultdict(list)
for n in range(1, 15):
    for G in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        g = tuple(tuple(G[v]) for v in range(n))
        s = tuple(nx.single_source_shortest_path_length(G, 0)[v] % 2 for v in range(n))
        zero = (0,)*n
        rc = tuple(rootcode(g, zero, v) for v in range(n))
        swaps = any(s[v] and rc[v] == rc[0] for v in range(n))
        aut = rootaut(g, zero, 0)*sum(s[v] == s[0] and rc[v] == rc[0] for v in range(n))
        centers = tuple(nx.center(G))
        for flip in range(1 if swaps else 2):
            side = tuple(x ^ flip for x in s)  # 0 = head, 1 = tail
            a = side.count(0)
            b = n-a
            if a > 7 or b > 9:
                continue
            by_size[a, b].append(len(T))
            T.append((g, side, rc, aut, centers))
sizes = sorted(by_size)

@cache
def markedroots(i, t):
    g = T[i][0]
    colors = tuple(int(v == t) for v in range(len(g)))
    return tuple(rootcode(g, colors, v) for v in range(len(g)))

@cache
def component_key(i, t, j, reverse):
    g, side, _, _, centers = T[i]
    colors = tuple(2 + 2*(s ^ reverse) + int(v in (t, j)) for v, s in enumerate(side))
    if len(centers) == 1:
        return rootcode(g, colors, centers[0])
    x, y = centers
    return node(-1, [rootcode(g, colors, x, y), rootcode(g, colors, y, x)])

def forests(a, b, c):
    for ss in combinations_with_replacement(
            [s for s in sizes if s[0] <= a and s[1] <= b and sum(s) <= a+b-c+1], c):
        if sum(x for x, y in ss) != a or sum(y for x, y in ss) != b:
            continue
        pools = [combinations_with_replacement(by_size[s], len(list(group)))
                 for s, group in groupby(ss)]
        for groups in product(*pools):
            yield tuple(i for group in groups for i in group)

def place(F, r, p, q):
    head = [(k, v) for k, i in enumerate(F) for v, s in enumerate(T[i][1]) if not s]
    tail = [(k, v) for k, i in enumerate(F) for v, s in enumerate(T[i][1]) if s]
    idx = {x: j for j, x in enumerate(head)}
    rows = tuple(sum(1 << idx[k, w] for w in T[F[k]][0][v]) for k, v in tail)
    aut = prod(T[i][3] for i in F)*prod(factorial(c) for c in Counter(F).values())
    def key(tk=-1, tv=-1, hk=-1, hv=-1, reverse=0):
        return tuple(sorted(component_key(i, tv if k == tk else -1, hv if k == hk else -1,
                                          reverse) for k, i in enumerate(F)))
    if not r:
        assert factorial(p)*factorial(q) % aut == 0
        yield key(), None, rows, factorial(p)*factorial(q)//aut
        return
    # Orbit-stabilizer twice: mark the tail copy, then the head copy under
    # its stabilizer. The forbidden edge between the two copies is a loop in D.
    to = defaultdict(list)
    for u, (k, v) in enumerate(tail):
        i = F[k]
        to[i, T[i][2][v]].append(u)
    for us in to.values():
        u = us[0]
        tk, tv = tail[u]
        ho = defaultdict(list)
        for j, (k, v) in enumerate(head):
            if rows[u] >> j & 1:
                continue
            i = F[k]
            rc = markedroots(i, tv) if k == tk else T[i][2]
            ho[i, k == tk, rc[v]].append(j)
        for js in ho.values():
            j = js[0]
            hk, hv = head[j]
            mult = len(us)*len(js)
            assert aut % mult == 0
            den = aut//mult
            assert factorial(p)*factorial(q) % den == 0
            adj = [x ^ ((1 << j) ^ (1 << p)) if ((x >> j) ^ (x >> p)) & 1 else x
                   for x in rows]
            adj[u], adj[q] = adj[q], adj[u]
            assert not (adj[q] >> p & 1)
            args = (tk, tv, hk, hv)
            yield (key(*args), key(*args, reverse=1) if p == q else None,
                   tuple(adj), factorial(p)*factorial(q)//den)

print("directory", work, "compiler", shutil.which("g++") or shutil.which("clang++"), flush=True)
print("rows: r p q h light_totals | oriented_orbits reversal_reps labeled_count sha256", flush=True)
grand = [0, 0, 0]
for r, p, q, h in sorted({(r, p, q, h) for r, p, q, l, h in profiles}):
    a, b = p+r, q+r
    c = a+b-h
    seen = {}
    keep, weights, reversal = [], [], []
    for F in forests(a, b, c):
        for canon, rev, adj, weight in place(F, r, p, q):
            assert canon not in seen
            seen[canon] = (rev, weight)
            if rev is None or canon <= rev:
                keep.append(adj)
                weights.append(weight)
                reversal.append(1 if rev is None or canon == rev else 2)
    for canon, (rev, weight) in seen.items():
        if rev is not None:
            assert seen[rev] == (canon, weight)
    expected = labeled(a, b, c)
    if r:
        numerator = expected*(a*b-h)
        assert numerator % (a*b) == 0
        expected = numerator//(a*b)
    assert sum(reversal) == len(seen)
    assert sum(w*m for w, m in zip(weights, reversal)) == expected
    assert sum(w for _, w in seen.values()) == expected
    A = np.asarray(keep, dtype="<u2").reshape(-1, b)
    W = np.asarray(weights, dtype="<u8")
    M = np.asarray(reversal, dtype="u1")
    digest = hashlib.sha256(A.tobytes()+W.tobytes()+M.tobytes()).hexdigest()
    filename = os.path.join(work, f"r{r}p{p}q{q}h{h}.npz")
    np.savez_compressed(filename, rows=A, weight=W, reversal=M)
    lights = [l for rr, pp, qq, l, hh in profiles if (rr, pp, qq, hh) == (r, p, q, h)]
    for j, x in enumerate((len(seen), len(keep), expected)):
        grand[j] += len(lights)*x
    print(r, p, q, h, lights, "|", len(seen), len(keep), expected, digest, flush=True)
print("profile-weighted totals (oriented, modulo reversal, labeled):", grand)
print("coverage audited; criticality not yet tested; seconds", round(time.monotonic()-start, 2))
```
