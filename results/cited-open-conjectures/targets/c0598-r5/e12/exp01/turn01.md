```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter
import numpy as np

A, B = (0, 1, 2), (3, 4, 5)
shore_edges = tuple(combinations(A, 2))
shapes = (0, 1, 3, 7)
triples = tuple(combinations(range(6), 3))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def mask_orbits(shape):
    edges = {e for i, e in enumerate(shore_edges) if shape >> i & 1}
    aut = [p for p in permutations(A)
           if {tuple(sorted((p[u], p[v]))) for u, v in edges} == edges]
    def image(m, p):
        return sum(1 << p[i] for i in bits(m))
    return [m for m in range(1, 8) if m == min(image(m, p) for p in aut)]

def build(a, b, sm_r, sm_x):
    # 6=r, 7=x, 8+i is private to i. Each of 6..13 has a false twin at +8.
    # The eight exterior fibers are independent pairs, complete between pairs.
    rows = [0] * 22
    def edge(i, j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    for i, j in product(A, B):
        edge(i, j)
    for off, m in ((0, a), (3, b)):
        for t, (i, j) in enumerate(shore_edges):
            if m >> t & 1:
                edge(off+i, off+j)
    contacts = [sm_r << 3, sm_x] + [1 << i for i in range(6)]
    for h, s in enumerate(contacts, 6):
        for v in (h, h+8):
            for q in bits(s):
                edge(q, v)
            for k in range(6, h):
                edge(k, v)
                edge(k+8, v)
    return rows

def induced_p6(rows):
    full = (1 << len(rows)) - 1
    def extend(path, available):
        if len(path) == 6:
            return path
        u = path[-1]
        cand = rows[u] & available
        remaining = available & ~(rows[u] | (1 << u))
        for v in bits(cand):
            hit = extend(path + (v,), remaining)
            if hit is not None:
                return hit
        return None
    for u in range(len(rows)):
        hit = extend((u,), full ^ (1 << u))
        if hit is not None:
            return hit
    return None

def reachable(C, D, closed):
    return any(all(closed[u] >> v & 1 for u, v in zip(C, dest))
               for dest in permutations(D))

def hood(s, closed):
    h = 0
    for i in bits(s):
        h |= closed[i]
    return h

def game(closed, outside_limit):
    # Ordered slots factor the universal quantifier over simultaneous cop moves.
    # Only the counts use unordered openings; repeats and passes are legal.
    n = len(closed)
    full = (1 << n) - 1
    m = np.array(closed, dtype=np.uint32)
    ext = (np.arange(n) >= 6).astype(np.int8)
    legal = (ext[:,None,None] + ext[None,:,None] + ext[None,None,:] <= outside_limit)
    t = np.uint32(full) ^ (m[:,None,None] | m[None,:,None] | m[None,None,:])
    t[~legal] = 0
    adj = [list(bits(s)) for s in closed]
    tables = [np.array([hood((v << j) & full, closed) for v in range(256)],
                       dtype=np.uint32) for j in range(0, n, 8)]
    ix = np.array(list(combinations_with_replacement(range(n), 3))).T
    ix = tuple(ix)
    valid = legal[ix]
    trace, lost_r, empty_A = [], None, None
    while True:
        t_open = t[ix][valid]
        trace.append((sum(int(s).bit_count() for s in t_open), int(np.count_nonzero(t_open))))
        if lost_r is None and not (int(t[A]) & (1 << 6)):
            lost_r = len(trace)-1
        if empty_A is None and not t[A]:
            empty_A = len(trace)-1
        h = np.zeros_like(t)
        for k, table in enumerate(tables):
            h |= table[(t >> (8*k)) & 255]
        h[~legal] = full
        for axis in range(3):
            z = np.moveaxis(h, axis, 0)
            out = np.empty_like(z)
            for i, moves in enumerate(adj):
                out[i] = np.bitwise_and.reduce(z[moves], axis=0)
            h = np.moveaxis(out, 0, axis)
        nxt = t & h
        if np.array_equal(nxt, t):
            return lost_r, empty_A, trace, len(t_open)
        t = nxt

orbits = {s: mask_orbits(s) for s in shapes}
print("Nonempty contact masks up to each shore's automorphisms:", orbits, flush=True)
counts = Counter()
depart = Counter()
r_loss = {1: Counter(), 3: Counter()}
shore_loss = {1: Counter(), 3: Counter()}
worst = None
witness = None
for a, b in product(shapes, repeat=2):
    for mr, mx in product(orbits[b], orbits[a]):
        key = (a, b, mr << 3, mx)
        E = build(a, b, mr, mx)
        n = len(E)
        F = (1 << n)-1
        H = F ^ 63
        N = [s | (1 << i) for i, s in enumerate(E)]
        assert all(E[i] & 63 for i in range(6, n))
        path = induced_p6(E)
        assert path is None, (key, path)
        counts["P6-free rooted graphs"] += 1
        if mr == orbits[b][0] and mx == orbits[a][0]:
            assert all(reachable(C, D, N) for C, D in product(triples, repeat=2))
        # T0 is already fixed for the 20 Q-triples: every exterior vertex
        # can reach a safe reply against each triple on this SAME graph.
        for C in triples:
            safe = F & ~(N[C[0]] | N[C[1]] | N[C[2]])
            assert not (safe & 63) and hood(safe, N) & H == H, (key, C)
        counts["all 20 simultaneous Q-reply requirements hold at fixed point"] += 1
        assert N[6] & (1 << 7) and not (N[6] & 7) and not (N[7] & 56)
        # From (A,r), try EVERY reachable z outside Q plus two distinct B cops,
        # not just z=x. Count passes and replies into Q wherever actually safe.
        for z in range(6, n):
            for u, v in combinations(B, 2):
                if not reachable(A, (z,u,v), N):
                    continue
                reply = N[6] & F & ~(N[z] | N[u] | N[v])
                depart[reply.bit_count()] += 1
                assert reply, (key, (z,u,v))
                if z == 7:
                    assert reply & (1 << 15)
        for lim in (1, 3):
            lr, ea, tr, openings = game(N, lim)
            r_loss[lim][lr] += 1
            shore_loss[lim][ea] += 1
            if lim == 3 and tr[-1][1] == openings:
                print("UNRESTRICTED COUNTEREXAMPLE:", key, E, tr, flush=True)
                raise SystemExit
            if lim == 1 and (worst is None or (ea if ea is not None else 10000) > worst):
                worst = ea if ea is not None else 10000
                witness = (key, tr)
print("Counts:", dict(counts))
print("Safe-reply multiplicities for one departure with an opposite-shore pair:", sorted(depart.items()))
print("First deletion round for (A,r), by maximum cops outside Q:", r_loss)
print("First empty round for opening A, by maximum cops outside Q:", shore_loss)
print("Representative attaining latest empty A with one outside:", witness)
print("Its unrestricted (state count, nonempty unordered openings) trace:",
      game([s | (1 << i) for i,s in enumerate(build(
          witness[0][0], witness[0][1], witness[0][2] >> 3, witness[0][3]))], 3)[2])
```
