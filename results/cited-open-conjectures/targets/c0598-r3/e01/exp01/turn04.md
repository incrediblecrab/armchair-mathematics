```python
from collections import Counter
from itertools import combinations, permutations
from math import comb, prod
from time import monotonic
import base64, zlib
import numpy as np
from pysat.solvers import Solver

# Leave the Cayley families: enumerate arbitrary one-vertex extensions
# of the two explicit P6-free, 3-cop graphs from the preceding runs.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

# For each labelled graph on five old vertices, find every adjacency
# pattern of the new vertex that makes the six vertices induce P6.
pairs = list(combinations(range(5), 2))
forbidden = {}
for path in permutations(range(6)):
    if path[0] > path[-1]:
        continue
    E = {tuple(sorted(e)) for e in zip(path, path[1:])}
    old = sum(1 << j for j, e in enumerate(pairs) if e in E)
    new = sum(1 << i for i in range(5) if (i, 5) in E)
    forbidden.setdefault(old, set()).add(new)
assert sum(map(len, forbidden.values())) == 360

def path_table(A):
    count = [0]*7
    def dfs(v, blocked, j):
        count[j] += 1
        if j < 6:
            for w in bits(A[v] & ~blocked):
                dfs(w, blocked | A[v], j+1)
    for v in range(len(A)):
        dfs(v, 1 << v, 1)
    return [count[1]] + [x//2 for x in count[2:]]

def game(A, h):
    n = len(A)
    full = (1 << n)-1
    closed = [x | (1 << i) for i, x in enumerate(A)]
    moves = [list(bits(x)) for x in closed]
    # Store every robber position for a labelled cop tuple in one word.
    dtype = np.uint32 if n <= 32 else np.uint64
    F = dtype(full)
    hit = np.zeros((n,)*h, dtype=dtype)
    for i in range(h):
        shape = [1]*h
        shape[i] = n
        hit |= np.array([1 << v for v in range(n)], dtype=dtype).reshape(shape)
    # From a set of unmarked robber destinations, take the union of
    # their closed neighborhoods to find all possible escaping sources.
    luts = []
    for off in range(0, n, 8):
        tab = [0]*256
        for b in range(1, 256):
            j = (b & -b).bit_length()-1
            tab[b] = tab[b & (b-1)] | (closed[off+j] if off+j < n else 0)
        luts.append(np.array(tab, dtype=dtype))
    W = hit.copy()
    rank = 0
    while True:
        bad = F ^ W
        esc = np.zeros_like(W)
        for j, tab in enumerate(luts):
            esc |= tab[(bad >> (8*j)).astype(np.uint8)]
        R = hit | (F ^ esc)
        T = R
        for i in range(h):
            src = np.moveaxis(T, i, 0)
            dst = np.empty_like(src)
            for v, mv in enumerate(moves):
                dst[v] = np.bitwise_or.reduce(src[mv], axis=0)
            T = np.moveaxis(dst, 0, i)
        if np.array_equal(T, W):
            return int(np.count_nonzero(W == F)), rank, (F ^ W, F ^ R)
        assert np.all((T & W) == W)
        W = T
        rank += 1
        if np.all(W == F):
            return n**h, rank, None

def experiment(name, A, translations, seconds):
    n = len(A)
    P = path_table(A)
    assert P[-2] > 0 and P[-1] == 0
    # Swaps within true- or false-twin classes are graph automorphisms.
    classes = []
    for v in range(n):
        for C in classes:
            w = C[0]
            if ((A[w] ^ A[v]) & ~((1 << w) | (1 << v))) == 0:
                C.append(v)
                break
        else:
            classes.append([v])
    blocks = [sum(1 << i for i in C) for C in classes]
    prefix = [[sum(1 << i for i in C[:j]) for j in range(len(C)+1)]
              for C in classes]
    def normalize(mask):
        return sum(p[(mask & B).bit_count()] for B, p in zip(blocks, prefix))

    print(name, "base P1..P6", P, "twin class sizes", list(map(len, classes)),
          flush=True)
    hist, raw = Counter(), Counter()
    best = None
    t0 = monotonic()
    with Solver(name="g3") as sat:
        # Empty neighborhood disconnects G. Full neighborhood gives a join.
        sat.add_clause(list(range(1, n+1)))
        sat.add_clause(list(range(-n, 0)))
        for C in classes:
            for u, v in zip(C, C[1:]):
                sat.add_clause([u+1, -(v+1)])
        count_clauses = 0
        for V in combinations(range(n), 5):
            signature = sum(((A[V[i]] >> V[j]) & 1) << t
                            for t, (i, j) in enumerate(pairs))
            for pattern in forbidden.get(signature, ()):
                sat.add_clause([-(v+1) if pattern >> i & 1 else v+1
                                for i, v in enumerate(V)])
                count_clauses += 1
        print("P6 obstruction clauses", count_clauses, flush=True)
        exhaustive = False
        while monotonic()-t0 < seconds:
            if not sat.solve():
                exhaustive = True
                break
            mask = sum(1 << (x-1) for x in sat.get_model() if 1 <= x <= n)
            assert normalize(mask) == mask
            vs = list(bits(mask))
            orbit = {normalize(sum(1 << p[v] for v in vs)) for p in translations}
            weight = len(orbit)*prod(comb(len(C), (mask & B).bit_count())
                                     for B, C in zip(blocks, classes))
            for m in orbit:
                sat.add_clause([-(v+1) if m >> v & 1 else v+1 for v in range(n)])
            G = [x | (((mask >> i) & 1) << n) for i, x in enumerate(A)] + [mask]
            good, rank, cert = game(G, 3)
            if good == 0:
                print("HIT", name, "new vertex", n, "neighbors", vs,
                      "k=6, P1..P6", path_table(G))
                for phase, table in zip(("cop", "robber"), cert):
                    data = np.ascontiguousarray(table.astype("<u8")).tobytes()
                    print(phase, "unmarked robber masks, C-order triples, LE uint64",
                          base64.b64encode(zlib.compress(data)).decode())
                raise SystemExit
            assert good == (n+1)**3
            c = next((h for h in (1, 2) if game(G, h)[0]), 3)
            key = c, rank
            hist[key] += 1
            raw[key] += weight
            if best is None or key > best[0]:
                best = (key, vs, path_table(G), good)
                assert best[2][-1] == 0
        print("exhaustive", exhaustive, "representatives", sum(hist.values()),
              "labelled extension neighborhoods", sum(raw.values()))
        print("(exact c, max three-cop rounds): representatives / neighborhoods",
              [(key, hist[key], raw[key]) for key in sorted(hist)])
        print("closest: ((c,rank),new neighbors,P1..P6,winning triple starts)", best,
              flush=True)

q = 12
def mul(x, y):
    return ((x % q + (1 if x < q else -1)*(y % q)) % q
            + q*((x//q) ^ (y//q)))
D = [[mul(x, y) for y in range(24)] for x in range(24)]
S = [2, 10] + [12+i for i in [0, 1, 2, 5, 6, 8, 9]]
experiment("dihedral-24", [sum(1 << row[s] for s in S) for row in D], D, 125)

X = [[x ^ y for y in range(32)] for x in range(32)]
S = [1, 2, 16, 19, 21, 22, 25, 26, 29, 30]
experiment("xor-32", [sum(1 << row[s] for s in S) for row in X], X, 135)
```
