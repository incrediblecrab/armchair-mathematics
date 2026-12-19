```python
import itertools as it
import math
from collections import Counter
import networkx as nx
import numpy as np

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
F = [f for f in it.combinations(range(12), 3) if all(e in E for e in it.combinations(f, 2))]
FE = [[E.index(e) for e in it.combinations(f, 2)] for f in F]
CE = [(i, j) for i, j in it.combinations(range(6), 2) if j-i != 3]

# Independent global-girth check: ordinary Floyd-Warshall on the two sheets.
# All tested graphs have a 9-cycle, so sentinel 32 cannot affect their odd girth.
def cover(n, edges, A, B):
    D = np.full((2*n, 2*n, len(A)), 32, np.uint8)
    for i in range(2*n):
        D[i, i] = 0
    for i, (u, v) in enumerate(edges):
        for X in (A, B):
            x = X[:, i]
            for p in (0, 1):
                w = np.where((x > 0) & ((x % 2) == p), x, np.uint8(32))
                for s in (0, 1):
                    a, b = u+n*s, v+n*(s^p)
                    np.minimum(D[a, b], w, out=D[a, b])
                    D[b, a] = D[a, b]
    for i in range(2*n):
        np.minimum(D, D[:, i:i+1] + D[i:i+1, :], out=D)
    return D

def girth(D):
    n = len(D)//2
    return D[np.arange(n), n+np.arange(n)].min(axis=0)

def cap_lengths(codes):
    A = np.empty((len(codes), 12), np.uint8)
    B = np.zeros_like(A)
    j = 0
    for i, (u, v) in enumerate(CE):
        if v < 3:
            A[:, i] = 2 if (u, v) == (0, 2) else 1
        else:
            A[:, i] = 2 + 2*((codes >> (2*j)) & 3)
            B[:, i] = 9-A[:, i]
            j += 1
    assert j == 9
    return A, B

cap_hist = Counter()
cap_signatures = Counter()
first = last = None
for base in range(0, 4**9, 2048):
    codes = np.arange(base, base+2048)
    A, B = cap_lengths(codes)
    D = cover(6, CE, A, B)
    g = girth(D)
    cap_hist.update(map(int, g))
    ok = g == 9
    if ok.any():
        if first is None:
            first = int(codes[ok][0])
        last = int(codes[ok][-1])
    summary = []
    for u, v, q in [(0, 1, 1), (0, 2, 2), (1, 2, 1)]:
        same = D[u, v+6*(q%2), ok]
        opp = D[u, v+6*(1-q%2), ok]
        assert np.all(same == q) and np.all(opp >= 9-q)
        summary.append(np.minimum(opp, 9))
    cap_signatures.update(map(tuple, np.array(summary, dtype=int).T.tolist()))
print("cap odd girths", sorted(cap_hist.items()),
      "opposite-parity boundary distance signatures (9 means >=9)", sorted(cap_signatures.items()),
      flush=True)

def centers():
    sums = [4, 4]+[9]*18
    seen, left, steps = set(), set(range(20)), []
    while left:
        def score(i):
            old = len(seen.intersection(FE[i]))
            return (0 if old==3 else math.comb(sums[i]-old-1, 2-old), -old, sums[i], i)
        i = min(left, key=score)
        left.remove(i)
        old = [e for e in FE[i] if e in seen]
        new = [e for e in FE[i] if e not in seen]
        seen.update(new)
        groups = [[] for _ in range(8**len(old))]
        for a in range(1, sums[i]-1):
            for b in range(1, sums[i]-a):
                q = (a, b, sums[i]-a-b)
                code = sum(q[j]*8**j for j in range(len(old)))
                groups[code].append(q[len(old):])
        counts = np.array(list(map(len, groups)), np.int32)
        start = np.cumsum(counts)-counts
        vals = np.array([v for group in groups for v in group], np.uint8).reshape((int(counts.sum()), len(new)))
        steps.append((old, new, counts, start, vals))
    def rec(A, d):
        if d == 20:
            yield A
            return
        old, new, counts, start, vals = steps[d]
        code = np.zeros(len(A), np.int32)
        for j, e in enumerate(old):
            code += A[:, e].astype(np.int32)*8**j
        n = counts[code]
        if not n.any():
            return
        ix = np.repeat(np.arange(len(A)), n)
        B = A[ix]
        if new:
            off = np.arange(len(ix))-np.repeat(np.cumsum(n)-n, n)
            B[:, new] = vals[start[code[ix]]+off]
        for lo in range(0, len(B), 4096):
            yield from rec(B[lo:lo+4096], d+1)
    yield from rec(np.zeros((1, 30), np.uint8), 0)

# Replace both disks simultaneously by worst-case shortcuts. For distinct
# corners with boundary length q, give them both q and 9-q. Every cap
# excursion is at least the shortcut of its parity. A short odd excursion
# returning to the same corner is already ruled out by the local cap test.
center_hist = Counter()
seam = sorted(set(FE[0]+FE[1]))
for A in centers():
    B = np.zeros_like(A)
    g = girth(cover(12, E, A, B))
    B[:, seam] = 9-A[:, seam]
    worst = girth(cover(12, E, A, B))
    assert np.array_equal(g, worst)
    center_hist.update(map(int, g))
ncap = cap_hist[9]
print("fixed adjacent faces: center and simultaneous worst-shortcut odd girths", sorted(center_hist.items()))
print("globally eligible labeled gluings, fixed face pair and all 30 pairs:",
      center_hist[9]*ncap**2, 30*center_hist[9]*ncap**2, flush=True)

# Rebuild one actual full gluing, not its shortcut graph, and verify a literal
# (7:3)-coloring on every path vertex as well as planarity and odd girth.
pole = 0
opp = next(v for v, d in nx.single_source_shortest_path_length(G, pole).items() if d == 3)
rings = [set(G[pole]), set(G[opp])]
long = [i for i, e in enumerate(E) if any(set(e) <= r for r in rings)]
L = [7 if i in long else 1 for i in range(30)]
L[long[0]] = 2
faces = [j for j, f in enumerate(FE) if sum(L[i] for i in f) == 4]
assert len(faces) == 2
C = [m for m in range(128) if m.bit_count()==3]
def compatible(a, b, ls):
    t = (a & b).bit_count()
    return all((1+2*t <= l) if l%2 else (2*(3-t) <= l) for l in ls)
def solve(n, edges, lengths, fixed):
    nb = [[] for _ in range(n)]
    for (u, v), ls in zip(edges, lengths):
        nb[u].append((v, ls))
        nb[v].append((u, ls))
    def rec(f):
        if len(f) == n:
            return f
        options = [(v, [a for a in C if all(w not in f or compatible(a, f[w], ls)
                                            for w, ls in nb[v])]) for v in range(n) if v not in f]
        v, opts = min(options, key=lambda x: (len(x[1]), x[0]))
        for a in opts:
            h = rec({**f, v:a})
            if h is not None:
                return h
    answer = rec(fixed)
    assert answer is not None
    assert all(compatible(answer[u], answer[v], ls) for (u,v),ls in zip(edges,lengths))
    return answer
colors = solve(12, E, [(l,) for l in L], {0:7})
paths = [(u, v, l) for (u, v), l in zip(E, L)]
corners = []
for j, (face, code) in enumerate(zip(faces, (first, last))):
    u, v = E[next(i for i in FE[face] if L[i] == 2)]
    w, = set(F[face])-{u, v}
    ids = [u, w, v, 12+3*j, 13+3*j, 14+3*j]
    corners.append(ids[:3])
    A, B = cap_lengths(np.array([code]))
    ls = [tuple(int(x) for x in (a, b) if x) for a, b in zip(A[0], B[0])]
    h = solve(6, CE, ls, {i: colors[ids[i]] for i in range(3)})
    for i in range(3, 6):
        colors[ids[i]] = h[i]
    for (a, b), lengths in zip(CE, ls):
        if b >= 3:
            paths.extend((ids[a], ids[b], l) for l in lengths)
masks = [colors[i] for i in range(18)]
H = nx.Graph()
H.add_nodes_from(range(18))
for u, v, l in paths:
    past = {colors[u]}
    parent = []
    for j in range(l):
        step = {}
        for a in sorted(past):
            for b in C:
                if not (a & b):
                    step.setdefault(b, a)
        parent.append(step)
        past = set(step)
    seq = [colors[v]]
    for step in reversed(parent):
        seq.append(step[seq[-1]])
    seq.reverse()
    assert seq[0] == colors[u]
    vertices = [u]
    for mask in seq[1:-1]:
        a = len(colors)
        colors[a] = mask
        vertices.append(a)
    vertices.append(v)
    for a, b in zip(vertices, vertices[1:]):
        assert a != b and not H.has_edge(a, b)
        H.add_edge(a, b)
assert all(colors[v].bit_count()==3 for v in H)
assert all(not colors[u]&colors[v] for u,v in H.edges())
assert nx.check_planarity(H)[0]
J = nx.Graph()
for u, v in H.edges():
    for s in (0, 1):
        J.add_edge((u,s),(v,1-s))
og = min(nx.shortest_path_length(J,(u,0),(u,1)) for u in H)
assert og == 9
print("explicit favorable gluing: short edge", E[long[0]], "seams", corners,
      "cap codes", (first,last), "terminal masks", masks,
      "vertices/edges/odd girth", (len(H),H.number_of_edges(),og))
```
