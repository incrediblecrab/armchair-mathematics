```python
import itertools as it
import math
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp

def bit(i, j):
    i, j = min(i, j), max(i, j)
    return j*(j-1)//2 + i

def edges(n, g):
    return [(i, j) for j in range(n) for i in range(j) if int(g) >> bit(i, j) & 1]

graphs = [[] for _ in range(9)]
for J in nx.graph_atlas_g():
    graphs[len(J)].append(sum(1 << bit(i, j) for i, j in J.edges()))
graphs = [np.array(a, dtype=np.int32) for a in graphs]

# Label every graph of order <=7 by its exact permutation orbit.
ids = []
for n in range(8):
    pairs = [(i, j) for j in range(n) for i in range(j)]
    perms = list(it.permutations(range(n)))
    N = len(perms)
    lut = []
    for k in range(0, len(pairs), 7):
        group = pairs[k:k+7]
        L = np.zeros((1 << len(group), N), dtype=np.int32)
        for h, (i, j) in enumerate(group):
            w = np.array([1 << bit(p[i], p[j]) for p in perms], dtype=np.int32)
            L[1<<h:2<<h] = L[:1<<h] | w
        lut.append(L)
    idx = np.full(1 << len(pairs), -1, dtype=np.int16)
    if n == 7:
        back = np.empty(len(idx), dtype=np.int16)
        pidx = np.arange(N, dtype=np.int16)
        subsets = np.zeros((N, 128), dtype=np.uint8)
        for j in range(n):
            w = np.array([1 << p[j] for p in perms], dtype=np.uint8)
            subsets[:, 1<<j:2<<j] = subsets[:, :1<<j] | w[:, None]
        unperm = np.argsort(subsets, axis=1).astype(np.uint8)
        orbit = np.empty((len(graphs[n]), 128), dtype=np.uint8)
    for h, g in enumerate(graphs[n]):
        images = np.zeros(N, dtype=np.int32)
        for k, L in enumerate(lut):
            images |= L[(int(g) >> (7*k)) & 127]
        idx[images] = h
        if n == 7:
            back[images] = pidx
            orbit[h] = subsets[images == g].min(axis=0)
    assert np.all(idx >= 0)
    ids.append(idx)

def induced(g, U):
    a = np.zeros_like(g)
    for j, v in enumerate(U):
        for i, w in enumerate(U[:j]):
            a |= ((g >> bit(v, w)) & 1) << bit(i, j)
    return a

# An 8-vertex rooted graph is determined by its deleted card and the
# automorphism orbit of the root neighborhood on that card.
ext = (graphs[7][:, None] | (np.arange(128, dtype=np.int32) << 21)).ravel()
key = np.full_like(ext, 1 << 29)
for v in range(8):
    U = [i for i in range(8) if i != v]
    card = induced(ext, U)
    nbr = np.zeros_like(ext)
    for i, w in enumerate(U):
        nbr |= ((ext >> bit(v, w)) & 1) << i
    h = ids[7][card].astype(np.int32)
    key = np.minimum(key, 128*h + orbit[h, unperm[back[card], nbr]])
key = np.unique(key)
assert len(key) == 12346
graphs[8] = graphs[7][key >> 7] | ((key & 127) << 21)

def connected(n, g):
    J = nx.empty_graph(n)
    J.add_edges_from(edges(n, g))
    return nx.is_connected(J)

graphs[8] = np.array([g for g in graphs[8] if connected(8, g)], dtype=np.int32)
assert len(graphs[8]) == 11117

def partitions(mask):
    if not mask:
        yield ()
        return
    v = mask & -mask
    rem = mask ^ v
    s = rem
    while True:
        for tail in partitions(rem ^ s):
            yield (v | s,) + tail
        if not s:
            break
        s = (s-1) & rem

# Axes: graph class, x exponent 0..3, q exponent 0..8.
# Truncating in x is exact for extracting a cubic gamma polynomial.
def blank(m):
    return np.zeros((m, 4, 9), dtype=np.int64)

def addterm(out, A, k, d):
    sign = 1 if d % 2 else -1
    for j in range(min(3, d)+1):
        if sign == 1:
            out[:, j:, k:] += A[:, :4-j, :9-k]
        else:
            out[:, j:, k:] -= A[:, :4-j, :9-k]

F = [blank(1)]
F[0][0, 0, 0] = 1
# C[s][b]: sum of F of quotients over connected b-block partitions
# of ALL s vertices, before inserting the q power or rank factor.
C = [{0: F[0]}]
eu = [1, 0, 0, 0]
for n in range(1, 9):
    full = (1 << n)-1
    m = len(graphs[n])
    F.append(blank(m))
    C.append({})
    if n < 8:
        C[n].update({b: blank(m) for b in range(1, n)})
    deleted = []
    for s in range(n):
        tmp = blank(len(graphs[s]))
        for b, A in C[s].items():
            addterm(tmp, A, s-b, n-b)
        deleted.append(tmp)
    us = [tuple(i for i in range(n) if S >> i & 1) for S in range(full)]
    parts = [[] for _ in range(n)]
    for p in partitions(full):
        b = len(p)
        if b < n:
            pairs = [(p[i], p[j]) for j in range(b) for i in range(j)]
            parts[b].append(([a for a in p if a & (a-1)], pairs[::-1]))
    for off in range(0, m, 768):
        g = graphs[n][off:off+768]
        r = len(g)
        rows = np.arange(r)
        H = F[n][off:off+r]
        if n <= 3:
            H[:, n, 0] = (-1)**n
        for U in us:
            s = len(U)
            H += deleted[s][ids[s][induced(g, U)]]
        adj = np.zeros((n, r), dtype=np.uint16)
        for i in range(n):
            for j in range(n):
                if i != j:
                    adj[i] |= (((g >> bit(i, j)) & 1) << j).astype(np.uint16)
        nb = np.zeros((full+1, r), dtype=np.uint16)
        con = np.zeros((full+1, r), dtype=bool)
        for S in range(1, full+1):
            v = S & -S
            nb[S] = nb[S ^ v] | adj[v.bit_length()-1]
            if S == v:
                con[S] = True
            else:
                T = S
                while T:
                    v = T & -T
                    T ^= v
                    con[S] |= con[S ^ v] & ((adj[v.bit_length()-1] & (S ^ v)) != 0)
        links = {}
        for b in range(1, n):
            counts = np.zeros((r, len(graphs[b])), dtype=np.int64)
            for blocks, pairs in parts[b]:
                good = con[blocks[0]]
                for a in blocks[1:]:
                    good = good & con[a]
                qm = np.zeros(r, dtype=np.int32)
                for a, c in pairs:
                    if (a, c) not in links:
                        links[a, c] = (nb[a] & c) != 0
                    qm <<= 1
                    qm |= links[a, c]
                counts[rows[good], ids[b][qm[good]]] += 1
            A = (counts @ F[b].reshape(len(graphs[b]), -1)).reshape(r, 4, 9)
            addterm(H, A, n-b, n-b)
            if n < 8:
                C[n][b][off:off+r] = A
    C[n][n] = F[n]
    eu = [(j+1)*eu[j] + ((n-j)*eu[j-1] if j else 0) for j in range(4)]
    assert np.all(F[n][:, :, 0] == eu)
    if n == 6:
        ix = np.flatnonzero(graphs[n] == (1 << 15)-1)[0]
        assert list(F[n][ix].sum(axis=1)) == [720, 15098, 56118, 56118]
    print("symbolic top columns complete:", n, m, flush=True)

u = sp.Symbol("u")
def trim(p):
    p = list(map(int, p))
    while p and not p[-1]:
        p.pop()
    return p

def exceptional(p):
    # Descartes first; isolate exactly on the parameter domain if needed.
    p = trim(p)
    if not p or (p[0] > 0 and min(p) >= 0):
        return [], {0}
    P = sp.Poly.from_list(p[::-1], gens=u)
    intervals = P.intervals(inf=0, eps=sp.Rational(1, 4))
    tests = {0}
    for (lo, hi), mult in intervals:
        tests.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    return intervals, tests

def disc3(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

B = np.array([[math.comb(j, k) if k <= j else 0 for k in range(9)]
              for j in range(9)], dtype=np.int64)
conv = np.convolve
for n in (7, 8):
    gam = F[n].copy()
    for i in range(1, 4):
        for j in range(i):
            gam[:, i] -= math.comb(n-1-2*j, i-j)*gam[:, j]
    shifted = gam @ B
    stats = Counter()
    degrees = Counter()
    smallest = None
    mindco = None
    for ix, g in enumerate(graphs[n]):
        if n == 7 and not connected(n, g):
            continue
        stats["supports"] += 1
        d, c, b, a = shifted[ix].astype(object)
        if np.all(shifted[ix] >= 0) and np.all(shifted[ix, :, 0] > 0):
            stats["positive_gamma_by_shift"] += 1
        if any(a):
            bb, cc, ad = conv(b, b), conv(c, c), conv(a, d)
            D = (conv(bb, cc) - 4*conv(conv(a, c), cc) - 4*conv(bb, conv(b, d))
                 - 27*conv(ad, ad) + 18*conv(ad, conv(b, c)))
            lead = a
        elif any(b):
            stats["generically_quadratic"] += 1
            D, lead = conv(c, c) - 4*conv(b, d), b
        else:
            stats["generically_at_most_linear"] += 1
            D, lead = [1], c if any(c) else d
        dp = trim(D)
        degrees[len(dp)-1] += 1
        if dp and min(dp) > 0:
            stats["all_discriminant_coefficients_strictly_positive"] += 1
        if dp:
            mindco = min(dp) if mindco is None else min(mindco, min(dp))
        if smallest is None or int(D[0]) < smallest[0]:
            smallest = (int(D[0]), edges(n, g), list(map(int, shifted[ix, :, 0])),
                        [trim(p) for p in gam[ix]])
        intervals, tests = exceptional(D)
        drops, extra = exceptional(lead)
        stats["discriminant_roots_on_q_ge_1"] += sum(k for _, k in intervals)
        stats["leading_coefficient_roots_on_q_ge_1"] += sum(k for _, k in drops)
        for z in tests | extra:
            vals = trim(sum(int(v)*z**k for k, v in enumerate(p)) for p in (d, c, b, a))
            assert vals and vals[0] > 0 and min(vals) >= 0
            ok = (disc3(*vals[::-1]) >= 0 if len(vals) == 4 else
                  vals[1]**2 >= 4*vals[0]*vals[2] if len(vals) == 3 else True)
            if not ok:
                print("CANDIDATE", n, edges(n, g), "q", z+1, "G", vals, flush=True)
                raise SystemExit
    print("RESULT", n, dict(stats), "discriminant degrees", dict(degrees),
          "minimum shifted discriminant coefficient", mindco,
          "minimum at q=1 (D, edges, G at 1, G rows ascending in q)", smallest,
          flush=True)
```
