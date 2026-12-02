```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
import hashlib
import numpy as np

# Pair order: 01,02,03,12,13,23. Mask bits: 1={0}, 2=Q, 4=N.
pairs = list(combinations(range(4), 2))
neg = [(m & 1) | ((m & 2) << 1) | ((m & 4) >> 1) for m in range(8)]
actions = [[(pairs.index(tuple(sorted((s[i], s[j])))), s[i] > s[j])
            for i, j in pairs] for s in permutations(range(4))]
seen = bytearray(8**6)
reps = []
for code in range(8**6):
    if seen[code]:
        continue
    m = tuple((code >> (3*i)) & 7 for i in range(6))
    orbit = {sum((neg[m[e]] if rev else m[e]) << (3*i)
                 for i, (e, rev) in enumerate(action)) for action in actions}
    assert min(orbit) == code
    for z in orbit:
        seen[z] = 1
    reps.append((m, len(orbit)))
assert sum(w for _, w in reps) == 8**6
print("S4 orbits per prime:", len(reps), flush=True)

@lru_cache(None)
def tables(p):
    q = {x*x % p for x in range(1, p)}
    g = min(set(range(1, p)) - q)
    typ = [1 if d == 0 else 2 if d in q else 4 for d in range(p)]
    tab = [[[sum(1 << (j*p+y) for y in range(p) if m & typ[(y-x) % p])
             for x in range(p)] for m in range(8)] for j in range(4)]
    # Sort cops by clique. Translate the first coordinate to 0; multiplication
    # by a nonzero square then normalizes the second coordinate to 0,1, or g.
    patterns = sorted(combinations_with_replacement(range(4), 3),
                      key=lambda t: -len(set(t)))
    triples = [(i*p, j*p+b, range(k*p, (k+1)*p))
               for i, j, k in patterns for b in (0, 1, g)]
    return tab, triples

def connected(m):
    reached = {0}
    for _ in range(3):
        for (i, j), v in zip(pairs, m):
            if v and (i in reached or j in reached):
                reached.update((i, j))
    return len(reached) == 4

def graph(p, m):
    tab, _ = tables(p)
    mat = [[7]*4 for _ in range(4)]
    for (i, j), v in zip(pairs, m):
        mat[i][j], mat[j][i] = v, neg[v]
    return [a | b | c | d for row in mat
            for a, b, c, d in zip(*(tab[j][row[j]] for j in range(4)))]

def dominating(p, h):
    full = (1 << len(h)) - 1
    for a, b, cs in tables(p)[1]:
        need = full & ~(h[a] | h[b])
        for c in cs:
            if h[c] & need == need:
                return a, b, c
    return None

def path6(p, h):
    full = (1 << len(h)) - 1
    adj = [u ^ (1 << i) for i, u in enumerate(h)]
    def extend(v, allowed, length):
        choices = adj[v] & allowed
        if length == 5:
            return (v, (choices & -choices).bit_length()-1) if choices else None
        after = allowed & ~h[v]
        while choices:
            bit = choices & -choices
            choices ^= bit
            tail = extend(bit.bit_length()-1, after, length+1)
            if tail is not None:
                return (v,) + tail
        return None
    for v in range(0, len(h), p):  # translate the first vertex to coordinate 0
        path = extend(v, full, 1)
        if path is not None:
            assert len(set(path)) == 6 and all(
                bool(h[path[i]] & (1 << path[j])) == (j == i+1)
                for i, j in combinations(range(6), 2))
            return path
    return None

@lru_cache(None)
def cop_indices(n):
    abc = np.array(list(combinations_with_replacement(range(n), 3))).T
    rank = np.full((n, n, n), -1, dtype=np.int32)
    ids = np.arange(abc.shape[1], dtype=np.int32)
    for i, j, k in permutations(range(3)):
        rank[abc[i], abc[j], abc[k]] = ids
    assert rank.min() == 0
    return abc, rank

def game(h):
    n = len(h)
    (a, b, c), rank = cop_indices(n)
    moves = [[j for j in range(n) if u & (1 << j)] for u in h]
    hh = np.array(h, dtype=np.uint64)
    R = np.uint64((1 << n)-1) ^ (hh[a] | hh[b] | hh[c])
    # A byte lookup expands a robber-safe set to its closed neighborhood.
    expand = []
    for off in range(0, n, 8):
        tab = [0]*256
        for z in range(1, 256):
            v = off + (z & -z).bit_length()-1
            tab[z] = tab[z & (z-1)] | (h[v] if v < n else 0)
        expand.append(np.array(tab, dtype=np.uint64))
    history = []
    while True:
        history.append(sum(int(z).bit_count() for z in R))
        can_reply = np.zeros_like(R)
        for t, tab in enumerate(expand):
            can_reply |= tab[(R >> (8*t)) & 255]
        t = can_reply[rank]
        # Three successive intersections range over every legal simultaneous
        # move, without storing transitions. All three move lists include pass.
        for axis in range(3):
            old = np.moveaxis(t, axis, 0)
            new = np.empty_like(old)
            for i, nb in enumerate(moves):
                new[i] = np.bitwise_and.reduce(old[nb], axis=0)
            t = np.moveaxis(new, 0, axis)
        nxt = R & t[a, b, c]
        if np.array_equal(nxt, R):
            break
        R = nxt
    return (bool(np.all(R != 0)), history, int(np.count_nonzero(R)), len(R),
            min(int(z).bit_count() for z in R),
            hashlib.sha256(R.astype("<u8").tobytes()).hexdigest())

for p in (7, 11):
    orb, labeled = Counter(), Counter()
    survivors = []
    sample = (1,)*6
    h = graph(p, sample)
    print("p", p, "all matching: dominating triple, induced P6:",
          dominating(p, h), path6(p, h), flush=True)
    for m, weight in reps:
        if not connected(m):
            stage = "disconnected"
        else:
            h = graph(p, m)
            dom = dominating(p, h)
            if dom is not None:
                assert (h[dom[0]] | h[dom[1]] | h[dom[2]]) == (1 << (4*p))-1
                stage = "dominating triple"
            elif path6(p, h) is not None:
                stage = "induced P6 after failing domination"
            else:
                stage = "needs game"
                survivors.append((m, weight))
        orb[stage] += 1
        labeled[stage] += weight
    print("p", p, "prefilters (orbits, labeled):",
          {s: (orb[s], labeled[s]) for s in orb}, flush=True)
    results = Counter()
    for i, (m, weight) in enumerate(survivors):
        result = game(graph(p, m))
        four = result[0]
        results[four, "orbits"] += 1
        results[four, "labeled"] += weight
        if four or i < 3:
            print("p", p, "masks", m, "weight", weight,
                  "(four cops necessary, safe-state totals by round, nonempty triples,"
                  " all triples, minimum safe-set size, fixed-point SHA256):",
                  result, flush=True)
    assert sum(labeled.values()) == 8**6
    print("p", p, "game results (False=three cops suffice):", dict(results),
          "counterexample templates:", results[True, "labeled"], flush=True)
```
