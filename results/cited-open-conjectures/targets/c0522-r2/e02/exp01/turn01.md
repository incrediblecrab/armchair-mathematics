```python
import itertools, random, time
from collections import Counter
import numpy as np

start = time.monotonic()
V = range(20)
edges = list(itertools.combinations(V, 2))
bits = [(1 << u) | (1 << v) for u, v in edges]
seed = {i for i, (u, v) in enumerate(edges)
        if not (u < 5 <= v < 10) or (u, v) == (0, 5)}

size = np.zeros(1 << 20, dtype=np.uint8)
for j in V:
    size[1 << j:2 << j] = size[:1 << j] + 1
half = np.flatnonzero(size == 10).astype(np.int32)
small = np.flatnonzero((size <= 8) & ((size & 1) == 0)).astype(np.int32)
assert len(half) == 184756
changes, tests = [], []
for b in bits:
    r = small[(small & b) == 0]
    changes.append((r, r | b))
    t = r[size[r] == 8]
    tests.append((t, t | b))

# Start with the complete-graph counts and delete the 24 missing A-B edges.
base = np.zeros(1 << 20, dtype=np.int16)
for j, count in enumerate([1, 1, 3, 15, 105, 945]):
    base[size == 2*j] = count
def drop(p, i):
    r, s = changes[i]
    p[s] -= p[r]
for i in sorted(set(range(190)) - seed):
    drop(base, i)
def witness(p, i):
    r, s = tests[i]
    hit = (p[s] == p[r])
    return int(s[hit.argmax()]) if hit.any() else 0
bridge = edges.index((0, 5))
seed_w = {edges[i]: witness(base, i) for i in sorted(seed)}
print("seed: edges, minimum P10, P(AB), P(AB-xy), P(T), indispensable edges:",
      len(seed), int(base[half].min()), int(base[1023]), int(base[1023 ^ bits[bridge]]),
      int(base[((1 << 20)-1) ^ 1023]), [e for e,w in seed_w.items() if w], flush=True)
assert base[half].min() > 0 and seed_w[0, 5]

def group(u):
    return "A" if u < 5 else "B" if u < 10 else "T"

def run(trial):
    rng = random.Random(901433 + trial)
    mode = trial % 6
    p, live = base.copy(), set(seed)
    deg = [0]*20
    missing = [0]*20
    for i, (u, v) in enumerate(edges):
        if i in live:
            deg[u] += 1
            deg[v] += 1
        else:
            missing[u] |= 1 << v
            missing[v] |= 1 << u
    t = list(range(10,20))
    rng.shuffle(t)
    cell = [0]*5 + [1]*5 + [0]*10
    for j,u in enumerate(t):
        cell[u] = 2 + j//5
    blocked = {}
    while True:
        candidates = [i for i in sorted(live) if i not in blocked and
                      min(deg[v] for v in edges[i]) > 12]
        if not candidates:
            break
        def priority(i):
            u,v = edges[i]
            slack = min(deg[u],deg[v])-12
            common = (missing[u] & missing[v]).bit_count()
            if mode == 0:
                return rng.random()
            if mode == 1:
                return slack + .35*(deg[u]+deg[v]-24) + 3*rng.random()
            if mode == 2:
                return 2*common + .35*slack + 2.5*rng.random()
            if mode == 3:
                return 5*(cell[u]==cell[v]) + .25*slack + 2*rng.random()
            if mode == 4:
                return 5*(cell[u]+cell[v]==5 and cell[u]!=cell[v]) + .3*slack + 3*rng.random()
            return 3*((cell[u]^cell[v])==2) + common + .3*slack + 3*rng.random()
        i = max(candidates, key=priority)
        w = witness(p, i)
        if w:
            blocked[i] = w
            continue
        drop(p, i)
        live.remove(i)
        u,v = edges[i]
        deg[u] -= 1
        deg[v] -= 1
        missing[u] |= 1 << v
        missing[v] |= 1 << u

    minimum = int(p[half].min())
    assert minimum > 0 and min(deg) >= 12
    # Ignore the degree floor here. Earlier witnesses persist under accepted deletions.
    ws = {i: blocked.get(i) or witness(p,i) for i in sorted(live)}
    rem = [i for i,w in ws.items() if not w]
    assert all(min(deg[v] for v in edges[i]) == 12 for i in rem)
    assert all(p[w] == p[w ^ bits[i]] > 0 and p[((1<<20)-1)^w] > 0
               for i,w in ws.items() if w)
    return rem, ws, live, deg, minimum, p

stats = [Counter() for _ in range(6)]
best = None
for trial in range(600):
    if trial and time.monotonic()-start > 240:
        break
    rem, ws, live, deg, minimum, p = run(trial)
    stats[trial%6][len(rem)] += 1
    key = (len(rem), -len(live))
    if best is None or key < best:
        best = key
        print("best trial, mode, removable, indispensable, edges, degrees, minP:",
              trial, trial%6, len(rem), len(live)-len(rem), len(live), dict(Counter(deg)), minimum,
              flush=True)
        record = (trial, sorted(edges[i] for i in seed-live),
                  dict(Counter(group(edges[i][0])+group(edges[i][1]) for i,w in ws.items() if w)))
        if rem:
            q = p.copy()
            drop(q,rem[0])
            sample = (edges[rem[0]], int(q[half].min()), int(np.count_nonzero(q[half])))
        else:
            print("COUNTEREXAMPLE edges and forced residual bitmasks:",
                  [(edges[i],w) for i,w in ws.items()], flush=True)
            sample = None
            break
print("runs by mode; histogram of removable edges:",
      [(sum(c.values()), sorted(c.items())) for c in stats])
print("best trial, deletions from seed, indispensable by type:", record)
print("best removable example (edge, minimum P10 after deletion, positive ten-sets):", sample)
```
