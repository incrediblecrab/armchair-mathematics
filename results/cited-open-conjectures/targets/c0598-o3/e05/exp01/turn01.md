```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def graph(n, edges):
    A = [0] * n
    for i, j in edges:
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A

def code(A, q):
    return sum(((A[i] >> j) & 1) << t
               for t, (i, j) in enumerate(combinations(q, 2)))

def project(m, q):
    return sum(((m >> v) & 1) << j for j, v in enumerate(q))

# A P6 using zero, one, or two new vertices. For two, we only
# need adjacent new vertices: this table tests a proposed robber move.
P6 = set()
bad1 = defaultdict(set)
bad2 = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    A = graph(6, zip(p, p[1:]))
    P6.add(code(A, range(6)))
    bad1[code(A, range(5))].add(A[5] & 31)
    if A[4] & (1 << 5):
        bad2[code(A, range(4))].add((A[4] & 15, A[5] & 15))
assert len(P6) == 360
badpair = {}
for k, pairs in bad2.items():
    T = np.zeros((16, 16), dtype=bool)
    for i, j in pairs:
        T[i, j] = True
    badpair[k] = T

def p6free(A):
    return all(code(A, q) not in P6 for q in combinations(range(len(A)), 6))

def vacancy(A):
    S = [mask(v for v in range(4, len(A)) if A[v] & 15 == 1 << d)
         for d in range(4)]
    while True:
        U = [mask(v for v in bits(S[i])
                  if all(i == j or A[v] & S[j] for j in range(4)))
             for i in range(4)]
        if U == S:
            return S
        S = U

def envelope(A):
    # All unpinned vertices have nonempty trace on D. Vertices of
    # multiple-core trace remain available for off-core cop maneuvers.
    b = len(A)
    T = [t for t in range(1 << b) if t & 15]
    for q in combinations(range(b), 5):
        F = bad1.get(code(A, q))
        if F:
            T = [t for t in T if project(t, q) not in F]
    l = len(T)
    possible = np.ones((l, l), dtype=bool)
    for q in combinations(range(b), 4):
        F = badpair.get(code(A, q))
        if F is not None:
            v = np.array([project(t, q) for t in T], dtype=int)
            possible &= ~F[v[:, None], v[None, :]]
    assert np.array_equal(possible, possible.T)
    B = A.copy()
    for i, t in enumerate(T):
        for j in bits(t):
            B[j] |= 1 << (b+i)
        B.append(t | mask(b + int(j) for j in np.flatnonzero(possible[i])))
    return B

def game(B, b):
    # Exact on the pins-only graph if b=len(B); otherwise cops are
    # restricted to pins and the robber gets the union of possible moves.
    closed = [x | 1 << i for i, x in enumerate(B)]
    full = (1 << len(B)) - 1
    C = list(combinations_with_replacement(range(b), 3))
    ix = {c:i for i, c in enumerate(C)}
    step = [list(bits(x & ((1 << b)-1))) for x in closed[:b]]
    moves = [sorted({ix[tuple(sorted(x))] for x in product(*(step[i] for i in c))})
             for c in C]
    live = [full & ~(closed[i] | closed[j] | closed[k]) for i,j,k in C]
    while True:
        pre = {}
        for m in set(live):
            w = 0
            for v in bits(m):
                w |= closed[v]
            pre[m] = w
        # The smallest reply sets first, for early exits.
        reach = [pre[m] for m in live]
        new = []
        for i, dest in enumerate(moves):
            w = live[i]
            for j in dest:
                w &= reach[j]
                if not w:
                    break
            new.append(w)
        if new == live:
            return {c:live[i] for i,c in enumerate(C)}
        live = new

cores = {
    'P4': [(0,1),(1,2),(2,3)],
    'claw': [(0,1),(0,2),(0,3)],
    'C4': [(0,1),(1,2),(2,3),(3,0)],
    'paw': [(0,1),(1,2),(2,0),(0,3)],
    'diamond': [(0,1),(0,2),(0,3),(1,2),(1,3)],
    'K4': list(combinations(range(4),2)),
}
E = list(combinations(range(4),2))
O = [tuple(j for j in range(4) if j != i) for i in range(4)]
for name, core in cores.items():
    coreA = graph(4, core)
    aut = [p for p in permutations(range(4))
           if code(coreA, p) == code(coreA, range(4))]
    roots = [r for r in range(4) if r == min(p[r] for p in aut)]
    counts = [0,0,0]
    totals = {r:0 for r in roots}
    survivors = {r:[] for r in roots}
    cache = {}
    for h in range(64):
        sat = graph(4, [e for j,e in enumerate(E) if h >> j & 1])
        A = graph(8, core + [(i,4+i) for i in range(4)] +
                  [(4+i,4+j) for i,j in E if sat[i] >> j & 1])
        if not p6free(A):
            continue
        assert sorted(x.bit_count() for x in sat) != [1,1,1,1]
        counts[0] += 1
        counts[1] += bool(any(vacancy(A)))
        counts[2] += all(game(A,8).values())
        for r in roots:
            # From a losing state at vacancy r choose a losing neighbor
            # after transfer to each other vacancy. Pin those three choices.
            if sat[r].bit_count() != 3:
                continue
            totals[r] += 1
            if h != min(code(sat,p) for p in aut if p[r] == r):
                continue
            if h not in cache:
                B = envelope(A)
                L = game(B, 8)
                cache[h] = (len(B)-8,
                            tuple(bool(L[O[i]] & (1 << (4+i))) for i in range(4)))
            nt, alive = cache[h]
            if all(alive):
                survivors[r].append((h,nt))
    print(name, 'labeled P6-free transversals / survive vacancy on pins alone / '
          'beat 3 cops on pins alone:', counts, flush=True)
    print('  rooted-star counts before symmetry:', totals,
          'unexcluded rooted-star orbit representatives (edge mask, extra types):',
          survivors, flush=True)
```
