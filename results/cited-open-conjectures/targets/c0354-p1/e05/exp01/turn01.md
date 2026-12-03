```python
from array import array
from base64 import b85encode
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import sys
import zlib
import numpy as np

out = Path(mkdtemp(prefix="shift-trade-", dir="."))
print("artifact directory:", out, flush=True)

def K(m, t):
    r = (m - t) // 2
    return (1 << (m - t - 2*r)) * sum(comb(t + 2*r, j) for j in range(r + 1))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def extrema(F):
    mi, ma = 100, 0
    for i, a in enumerate(F):
        for j in range(i + 1):
            b = F[j]
            mi = min(mi, (a & b).bit_count())
            ma = max(ma, (a | b).bit_count())
    return mi, ma

def experiment(n, target, seconds):
    N = 1 << n
    full = N - 1
    ranks = range(2, n - 2)
    V = [a for a in range(N) if a.bit_count() in ranks]
    benchmark = [K(m, 2)*K(n-m, 3) for m in ranks]
    assert max(benchmark) == target - 1
    # First four coordinates for inclusion, last nine for omission.
    Y = 511 << (n - 9)
    prod = [a for a in V if (a & 15).bit_count() >= 3 and (a & Y).bit_count() <= 3]
    assert len(prod) == max(benchmark) and extrema(prod) == (2, n-3)
    print("n", n, "split counts in order m=2,...,n-3:", benchmark,
          "verified product:", len(prod), (2, n-3), flush=True)

    # up[c] represents every membership variable implying x_c by adjacent shifts.
    up = [0]*N
    shifts = 0
    for a in reversed(V):
        u = 1 << a
        moves = a & ~(a >> 1) & (full >> 1)
        shifts += moves.bit_count()
        while moves:
            b = moves & -moves
            u |= up[a+b]
            moves ^= b
        up[a] = u

    # low[j][a] selects the j smallest points, or all points if fewer.
    low = [[0]*N]
    for j in range(1, n+1):
        prev = low[-1]
        low.append([prev[a] | ((a ^ prev[a]) & -(a ^ prev[a])) for a in range(N)])

    # Propagate each canonical conflict through both arguments' shift implications.
    bad = [0]*N
    canonical = 0
    for a in V:
        k = a.bit_count()
        row = 0
        for ell in ranks:
            h = max(2, k + ell - n + 3)
            c = low[ell][(full ^ a) | low[h-1][a]]
            assert c.bit_count() == ell and (a & c).bit_count() < h
            row |= up[c]
            canonical += 1
        moves = (a >> 1) & ~a
        while moves:
            b = moves & -moves
            row |= bad[a-b]
            moves ^= b
        bad[a] = row
    del up, low

    # Self-conflicting principal ideals force their membership variables false.
    live = [a for a in V if not ((bad[a] >> a) & 1)]
    livebits = sum(1 << a for a in live)
    live.sort(key=lambda a: ((bad[a] & livebits).bit_count(), a))
    idx = np.array(live, dtype=int)
    def compress(row):
        buf = np.frombuffer(row.to_bytes(N//8, "little"), dtype=np.uint8)
        return int.from_bytes(np.packbits(np.unpackbits(buf, bitorder="little")[idx],
                                          bitorder="little").tobytes(), "little")
    adj = [compress(bad[a]) for a in live]
    del bad
    s = len(live)
    U = (1 << s) - 1
    mat = np.array([np.unpackbits(np.frombuffer(x.to_bytes((s+7)//8, "little"),
                                               dtype=np.uint8), bitorder="little")[:s]
                    for x in adj])
    assert np.array_equal(mat, mat.T) and not mat.diagonal().any()
    del mat
    assert all(a in set(live) for a in prod)
    iprod = compress(sum(1 << a for a in prod))
    assert all(not (adj[i] & iprod) for i in bits(iprod))

    # Each pair (row,dom) is a complete bipartite forbidden subgraph:
    # every member of dom conflicts with every member of row.
    twins = {}
    for i, row in enumerate(adj):
        twins[row] = twins.get(row, 0) | (1 << i)
    cuts = {}
    for row, group in twins.items():
        if row:
            dom = 0
            for other, g in twins.items():
                if row & other == row:
                    dom |= g
            pivot = live[(group & -group).bit_length()-1]
            cuts[pivot] = (row, dom)
    pivots = sorted(cuts, key=lambda a: -min(x.bit_count() for x in cuts[a]))
    print("membership variables", len(V), "shift implications", shifts,
          "canonical exclusions before deduplication", canonical,
          "live variables", s, "conflict edges", sum(x.bit_count() for x in adj)//2,
          "distinct rows", len(twins), flush=True)

    # A conflict clique contributes at most one member. The leaf certificate
    # is the deterministic first-fit partition implicit in this routine.
    def cover(P, early=True):
        colors = 0
        while P:
            if early and colors + P.bit_count() < target:
                return colors + P.bit_count()
            Q = P
            while Q:
                b = Q & -Q
                P ^= b
                Q &= adj[b.bit_length()-1]
            colors += 1
            if early and colors >= target:
                return colors
        return colors

    print("root clique-cover upper bound", cover(U, False), flush=True)
    tree = array("H")
    nodes = leaves = 0
    deadline = monotonic() + seconds

    class Witness(Exception):
        pass
    class Budget(Exception):
        pass

    def search(P):
        nonlocal nodes, leaves
        nodes += 1
        if nodes % 32 == 0 and monotonic() >= deadline:
            raise Budget
        if P.bit_count() < target or cover(P) < target:
            tree.append(0)
            leaves += 1
            return
        best, key = 0, (0, 0)
        for a in pivots:
            x, y = cuts[a]
            i, j = (P & x).bit_count(), (P & y).bit_count()
            score = (min(i, j), max(i, j))
            if i and j and score > key:
                key, best = score, a
        if not best:
            assert all(not (adj[i] & P) for i in bits(P))
            raise Witness(P)
        tree.append(best)
        x, y = cuts[best]
        search(P & ~x)
        search(P & ~y)

    try:
        search(U)
    except Budget:
        print("INCONCLUSIVE", n, "target >=", target, "nodes visited", nodes,
              "closed leaves", leaves, flush=True)
        return
    except Witness as w:
        F = {live[i] for i in bits(w.args[0])}
        for a in reversed(V):
            if a in F:
                moves = (a >> 1) & ~a
                while moves:
                    b = moves & -moves
                    F.add(a-b)
                    moves ^= b
        F = sorted(F)
        mi, ma = extrema(F)
        assert len(F) >= target and mi >= 2 and ma <= n-3
        raw = sum(1 << a for a in F).to_bytes(N//8, "little")
        (out / f"witness-{n}.bits").write_bytes(raw)
        print("WITNESS", n, len(F), mi, ma, "little-endian membership bitset zlib/base85:",
              b85encode(zlib.compress(raw, 9)).decode(), flush=True)
        return

    # Replay: no branch heuristic or solver status is trusted by this checker.
    it = iter(tree)
    def check(P):
        a = next(it)
        if not a:
            assert P.bit_count() < target or cover(P, False) < target
        else:
            x, y = cuts[a]
            assert x & y == 0 and all(adj[i] & x == x for i in bits(y))
            check(P & ~x)
            check(P & ~y)
    check(U)
    assert next(it, None) is None
    if sys.byteorder != "little":
        tree.byteswap()
    proof = zlib.compress(tree.tobytes(), 9)
    path = out / f"unsat-{n}-ge{target}.u16le.zlib"
    path.write_bytes(proof)
    print("CHECKED INFEASIBLE", n, "target >=", target, "nodes", nodes,
          "leaves", leaves, "proof bytes", len(proof), "sha256", sha256(proof).hexdigest(),
          "path", path, flush=True)
    if len(proof) <= 5000:
        print("proof base85", b85encode(proof).decode(), flush=True)

for n, target in [(13, 651), (14, 1301)]:
    experiment(n, target, 105)
```
