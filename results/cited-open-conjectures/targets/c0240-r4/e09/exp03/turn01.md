```python
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
import signal
import networkx as nx

R = (1 << 13) - 1
def mul(s, a):
    return sum(1 << (a*x % 13) for x in range(13) if s >> x & 1)

rows = [s for s in range(R+1) if mul(s, 3) == s]
assert len(rows) == 32
units = {s: [mul(s, a) for a in range(1, 13)] for s in rows}
triple = [mul(s, 3) for s in range(R+1)]

def g(h):
    a, b, c = h & R, (h >> 13) & R, h >> 26
    return triple[c] | (triple[a] << 13) | (triple[b] << 26)

def rot(s, x):
    return ((s << x) | (s >> (13-x))) & R

def blocks(T):
    # Shift index 13*i+x denotes translation by (i,x).
    return [sum(rot(T[(j-i) % 3], x) << (13*j) for j in range(3))
            for i in range(3) for x in range(13)]

def subholes(h):
    x = h
    while True:
        yield x
        if not x:
            break
        x = (x-1) & h

def canon(T):
    # Row rotations and column scalings commute with g; row reflections need not.
    return min(tuple(units[T[(i+j) % 3]][a] for i in range(3))
               for j in range(3) for a in range(12))

raw, periodic, reps = Counter(), Counter(), defaultdict(Counter)
for T in product(rows, repeat=3):
    d = sum(x.bit_count() for x in T)
    if d not in (9, 10):
        continue
    raw[d] += 1
    if len(set(blocks(T))) != 39:
        periodic[d] += 1
    else:
        reps[d][canon(T)] += 1

class SearchDeadline(Exception):
    pass

def stop(*args):
    raise SearchDeadline

signal.signal(signal.SIGALRM, stop)

def investigate(T):
    bs = blocks(T)
    W = {}
    for i, b in enumerate(bs):
        bit = 1 << i
        for h in subholes(b):
            W[h] = W.get(h, 0) | bit

    groups = defaultdict(list)
    norbits = 0
    for h, w in W.items():
        if w.bit_count() < 3:
            continue
        k = g(h)
        orbit = sorted({h, k, g(k)})
        if h != orbit[0]:
            continue
        ws = tuple(sorted({W[x] for x in orbit}))
        if not all(a & b for a, b in combinations_with_replacement(ws, 2)):
            continue
        # Identical witness profiles can coexist and have identical neighbors.
        groups[ws].extend(orbit)
        norbits += 1

    keys = sorted(groups)
    n = len(keys)
    wt = [len(groups[k]) for k in keys]
    adj = [0]*n
    G = nx.Graph()
    G.add_nodes_from((v, {"weight": w}) for v, w in enumerate(wt))
    for v, a in enumerate(keys):
        for u in range(v):
            if all(x & y for x in a for y in keys[u]):
                adj[v] |= 1 << u
                adj[u] |= 1 << v
                G.add_edge(v, u)

    lo, hi, chosen = 0, sum(wt), []
    for order in (sorted(range(n), key=lambda v: (-wt[v], -adj[v].bit_count(), v)),
                  sorted(range(n), key=lambda v: (-adj[v].bit_count(), -wt[v], v))):
        colors, costs, clique, used = [], [], [], 0
        for v in order:
            if used & adj[v] == used:
                clique.append(v)
                used |= 1 << v
            for i, color in enumerate(colors):
                if not (color & adj[v]):
                    colors[i] |= 1 << v
                    costs[i] = max(costs[i], wt[v])
                    break
            else:
                colors.append(1 << v)
                costs.append(wt[v])
        score = sum(wt[v] for v in clique)
        if score > lo:
            lo, chosen = score, clique
        hi = min(hi, sum(costs))
    if lo < hi:
        try:
            signal.setitimer(signal.ITIMER_REAL, 1.5)
            clique, score = nx.algorithms.clique.max_weight_clique(G, weight="weight")
            assert lo <= score <= hi
            lo, hi, chosen = score, score, clique
        except SearchDeadline:
            pass
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)

    H = {h for v in chosen for h in groups[keys[v]]}
    assert len(H) == lo
    return lo, hi, sum(wt), norbits, n, H

def certificate(T, H, win):
    maximal = []
    for h in sorted(H, key=lambda x: (-x.bit_count(), x)):
        if not any(h & m == h for m in maximal):
            maximal.append(h)
    bs = blocks(T)
    shifts = []
    for i, h in enumerate(maximal):
        row = []
        for k in maximal[i:]:
            union = h | k
            row.append(next(j for j, b in enumerate(bs) if union & b == union))
        shifts.append(row)
    closed = {s for m in maximal for s in subholes(m)}
    assert H <= closed and {g(h) for h in closed} == closed
    print("certificate: rows, closure size, maximal-hole count, maximal g-orbit reps:",
          T, len(closed), len(maximal),
          sorted(h for h in maximal if h == min(h, g(h), g(g(h)))))
    if win:
        print("maximal holes in table order:", maximal)
        print("upper triangular covering shifts, diagonals included:", shifts)

for d in (9, 10):
    print("d, labelled, periodic, aperiodic classes:",
          d, raw[d], periodic[d], len(reps[d]), flush=True)
    records = []
    best = None
    for T, multiplicity in sorted(reps[d].items()):
        lo, hi, pool, orbits, vertices, H = investigate(T)
        records.append((T, multiplicity, lo, hi, pool, orbits, vertices))
        if best is None or lo > best[0]:
            best = (lo, T, H)
        if lo > 2**d:
            certificate(T, H, True)
            raise SystemExit
    assert sum(r[1] for r in records) + periodic[d] == raw[d]
    print("largest total admissible orbit weight, orbit count, compressed vertex count:",
          *(max(r[j] for r in records) for j in (4, 5, 6)))
    print("exact clique weight -> number of classes:",
          sorted(Counter(lo for _, _, lo, hi, *_ in records if lo == hi).items()))
    print("nonexact (rows, lower, upper):",
          [(T, lo, hi) for T, _, lo, hi, *_ in records if lo != hi])
    print("largest certified upper bound:", max(r[3] for r in records))
    print("classes not ruled out:", [r[0] for r in records if r[3] > 2**d])
    certificate(best[1], best[2], False)
```
