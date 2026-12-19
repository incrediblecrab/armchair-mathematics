```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def pmask(s, g):
    return sum(g[i] for i in bits(s))

def seed(name):
    if name == "Petersen":
        V = list(combinations(range(5), 2))
        H = tuple(sum(1 << j for j, w in enumerate(V) if not set(v).intersection(w)) for v in V)
        G = [tuple(1 << V.index(tuple(sorted(p[i] for i in v))) for v in V)
             for p in permutations(range(5))]
    else:
        def rep(z):
            return min(z, z ^ 31)
        H = tuple(sum(1 << (i ^ s) for s in (1, 2, 4, 8, 15)) for i in range(16))
        G = []
        for p in permutations(range(5)):
            g = [rep(sum(1 << p[i] for i in bits(z))) for z in range(16)]
            G.extend(tuple(1 << (y ^ t) for y in g) for t in range(16))
    assert len(set(G)) == len(G)
    return H, G

def path_data(H, project):
    levels = [[] for _ in range(7)]
    cl = [z | (1 << i) for i, z in enumerate(H)]
    def walk(u, first, rest, W, blocked, k):
        nextblocked = blocked | cl[u]
        levels[k].append((first, rest, W, nextblocked))
        if k < 6:
            for v in bits(H[u] & ~blocked):
                walk(v, first, rest | project[v], W | (1 << v), nextblocked, k + 1)
    for i in range(len(H)):
        walk(i, project[i], 0, 1 << i, 0, 1)
    return levels

@lru_cache(None)
def reply_tables(rob):
    cl = [z | (1 << i) for i, z in enumerate(rob)]
    tables = []
    for shift in range(0, len(rob), 8):
        t = [0] * 256
        for u in range(1, 256):
            b = u & -u
            v = shift + b.bit_length() - 1
            t[u] = t[u ^ b] | (cl[v] if v < len(rob) else 0)
        tables.append(np.array(t, dtype=np.uint64))
    return tables

def evasion(H, rob):
    # Ordered cop pairs; E[i,j] is a bitset of robber locations at cop-to-move.
    m = len(H)
    full = (1 << len(rob)) - 1
    cl = [s | (1 << i) for i, s in enumerate(H)]
    lists = [list(bits(s)) for s in cl]
    width = max(map(len, lists))
    nb = np.array([a + [i] * (width - len(a)) for i, a in enumerate(lists)], dtype=np.intp)
    c = np.array(cl, dtype=np.uint64)
    safe = np.uint64(full) & ~(c[:, None] | c[None, :])
    E = safe.copy()
    rounds = 0
    while True:
        reply = np.zeros_like(E)
        for h, tab in enumerate(reply_tables(rob)):
            reply |= tab[(E >> (8*h)) & 255]
        one = np.bitwise_and.reduce(reply[nb], axis=1)
        joint = np.bitwise_and.reduce(one.T[nb], axis=1).T
        new = safe & joint
        if np.array_equal(new, E):
            nz = np.count_nonzero(E)
            assert nz in (0, m*m), ("mixed openings on connected graph", nz)
            return sum(int(z).bit_count() for z in E.flat), rounds
        E = new
        rounds += 1

def trace_orbits(q, G, rules, copies):
    # B = fibers with at least one nonneighbor of x.
    # P = partially selected fibers. Only possible for two-copy fibers.
    U = (1 << q) - 1
    seen = set()
    for B in range(U + 1):
        if B in seen:
            continue
        ims = [pmask(B, g) for g in G]
        orb = set(ims)
        seen.update(orb)
        forced = 0
        for a, bcd in rules:
            if bcd & B == bcd:
                forced |= a
        if forced & ~B:
            continue
        stab = [g for g, im in zip(G, ims) if im == B]
        free = B & ~forced if copies == 2 else 0
        P = free
        used = set()
        while True:
            if P not in used:
                op = {pmask(P, g) for g in stab}
                used.update(op)
                A = (U ^ B) | P
                if A:
                    weight = len(orb) * len(op) * (1 << P.bit_count())
                    S = A if copies == 1 else A | ((U ^ B) << q)
                    yield A, B, S, weight
            if P == 0:
                break
            P = (P - 1) & free

def check_seed(name, copies):
    Q, G = seed(name)
    q = len(Q)
    # For five-bit words antipodal pairs are independent false twins.
    # Quotient by these pairs gives the four-bit distance-{1,4} graph.
    n = q * copies
    H = tuple(sum(Q[i % q] << (j*q) for j in range(copies)) for i in range(n))
    if name != "Petersen":
        d = 4 if copies == 1 else 5
        labels = list(range(16)) if copies == 1 else list(range(16)) + [i ^ 31 for i in range(16)]
        assert all(bool(H[i] >> j & 1) == ((labels[i] ^ labels[j]).bit_count() in (1, 4))
                   for i in range(n) for j in range(n))
    proj = [1 << (i % q) for i in range(n)]
    L = path_data(H, proj)
    counts = [len(a) for a in L[1:]]
    print(name, copies, "ordered induced paths P1..P6:", counts,
          "unattached two-cop (evasion states, strict deletion rounds):", evasion(H, H), flush=True)
    assert counts[-1] == 0
    rules = {(a, t) for a, t, _, _ in L[4]}

    # Delete x from a putative induced P6. Its arms have lengths
    # (0,5), (1,4), or (2,3), and distinct arms must be anticomplete.
    forbidden = {(a, t) for a, t, _, _ in L[5]}
    for i, j in [(1, 4), (2, 3)]:
        for a, t, _, closed in L[i]:
            for b, u, W, _ in L[j]:
                if not closed & W:
                    forbidden.add((a | b, t | u))
    on, off = np.array(sorted(forbidden), dtype=np.uint64).T
    # Projection preserves feasibility: two projected occurrences of the same
    # color in one fiber would be twins in P6, which P6 does not have.
    orbits, labeled, rounds = Counter(), Counter(), Counter()
    witnesses = []
    for A, B, S, weight in trace_orbits(q, G, rules, copies):
        has6 = bool(np.any(((on & A) == on) & ((off & B) == off)))
        J = tuple(s | (((S >> i) & 1) << n) for i, s in enumerate(H)) + (S,)
        survivors, r = evasion(J, H)
        key = ("P6-present" if has6 else "P6-free", "evades" if survivors else "captured")
        orbits[key] += 1
        labeled[key] += weight
        rounds[(key, r)] += 1
        if survivors and len(witnesses) < 10:
            direct = path_data(J, [1 << i for i in range(n+1)])
            assert bool(direct[6]) == has6
            assert not any(a == 1 << n for a, _, _, _ in direct[5])
            witnesses.append((list(bits(S)), len(direct[6]), survivors))
    print("orbit counts:", dict(orbits), "labeled counts:", dict(labeled),
          "round histograms over orbits:", dict(rounds),
          "rooted failures (S, ordered P6s, evasion states):", witnesses, flush=True)

for name, copies in [("Petersen", 1), ("binary", 1), ("binary", 2)]:
    check_seed(name, copies)
```
