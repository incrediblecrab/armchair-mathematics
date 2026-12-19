```python
from bisect import bisect_right
from collections import Counter, defaultdict, deque
from itertools import combinations
from random import Random

V = range(42)  # 0..20 = P_i; 21..41 = L_j
B = [(v - 1) % 3 if v < 21 else (v - 21) % 3 for v in V]
E = set()
for j in range(21):
    for d in (0, 1, 4, 14, 16):
        p, l = (j + d) % 21, 21 + j
        E.update(((p, l), (l, p)))
E = sorted(E)
N = [sorted(y for x, y in E if x == v) for v in V]
assert all(len(a) == 5 for a in N)
exits = {(x, y) for x, y in E if B[x] == 0 != B[y]}
entries = {(x, y) for x, y in E if B[x] != 1 == B[y]}
common = exits & entries

def grouped_triples(arcs):
    groups = defaultdict(list)
    for t in combinations(sorted(arcs), 3):
        if len({x for x, y in t}) == len({y for x, y in t}) == 3:
            groups[tuple(e for e in t if e in common)].append(t)
    return groups

X, Y = grouped_triples(exits), grouped_triples(entries)
perm = [[(v // 21) * 21 + (a * (v % 21) + b) % 21 for v in V]
        for a in (1, 4, 16) for b in range(0, 21, 3)]
assert all(all((p[x], p[y]) in E and B[x] == B[p[x]] for x, y in E)
           for p in perm)

def orbit(t, u):
    return min((tuple(sorted((p[x], p[y]) for x, y in t)),
                tuple(sorted((p[x], p[y]) for x, y in u))) for p in perm)

# One bit per deletion scenario. Each propagation is an ordinary directed
# reachability step, performed simultaneously for all 904 induced digraphs.
cuts = [s for k in range(3) for s in combinations(V, k)]
assert len(cuts) == 904
ALL = (1 << len(cuts)) - 1
live = [sum(1 << i for i, s in enumerate(cuts) if v not in s) for v in V]
roots = [0] * 42
for i, s in enumerate(cuts):
    roots[next(v for v in V if v not in s)] |= 1 << i

def propagate(adj, seed, target=None, need=0):
    r = seed.copy()
    q = deque(i for i, m in enumerate(r) if m)
    pending = set(q)
    while q:
        x = q.popleft()
        pending.remove(x)
        for y in adj[x]:
            new = r[x] & live[y] & ~r[y]
            if new:
                r[y] |= new
                if y == target and r[y] == need:
                    return r
                if y not in pending:
                    q.append(y)
                    pending.add(y)
    return r

def strong(out, inc):
    return propagate(out, roots) == live and propagate(inc, roots) == live

def failed_bypass(out, x, y):
    need = live[x] & live[y]
    seed = [0] * 42
    seed[x] = need
    missing = need & ~propagate(out, seed, y, need)[y]
    return cuts[(missing & -missing).bit_length() - 1] if missing else None

def minimize(t, u, rng):
    host = set(E) - (exits - set(t)) - (entries - set(u))
    out, inc = [set() for _ in V], [set() for _ in V]
    for x, y in host:
        out[x].add(y)
        inc[y].add(x)
    if not strong(out, inc):
        return None
    locked = set(t) | set(u)
    while True:
        candidates = sorted((x, y) for x in V if len(out[x]) > 3
                            for y in out[x] if len(inc[y]) > 3 and (x, y) not in locked)
        if not candidates:
            break
        def damage(e):
            x, y = e
            return (int(len(out[x]) == 4 and len(inc[x]) == 3)
                    + int(len(inc[y]) == 4 and len(out[y]) == 3))
        best = min(map(damage, candidates))
        x, y = rng.choice([e for e in candidates if damage(e) == best])
        out[x].remove(y)
        if failed_bypass(out, x, y) is None:
            inc[y].remove(x)
        else:
            out[x].add(y)
            locked.add((x, y))
    assert strong(out, inc)
    assert {(x, y) for x, y in exits if y in out[x]} == set(t)
    assert {(x, y) for x, y in entries if y in out[x]} == set(u)

    # Reconstruct and check a sole-crossing partition for every retained arc.
    witness = []
    for x, y in sorted((x, y) for x in V for y in out[x]):
        if (x, y) in t:
            s = tuple(b for a, b in t if b != y)
        elif (x, y) in u:
            s = tuple(a for a, b in u if a != x)
        elif len(out[x]) == 3:
            s = tuple(out[x] - {y})
        elif len(inc[y]) == 3:
            s = tuple(inc[y] - {x})
        else:
            out[x].remove(y)
            s = failed_bypass(out, x, y)
            out[x].add(y)
        assert s is not None and len(s) == 2 and not {x, y}.intersection(s)
        U, q = {x}, [x]
        for a in q:
            for b in out[a]:
                if (a, b) != (x, y) and b not in s and b not in U:
                    U.add(b)
                    q.append(b)
        W = set(V) - U - set(s)
        assert y in W and [(a, b) for a in U for b in out[a] & W] == [(x, y)]
        witness.append((x, y, *sorted(s)))
    defect = sum(len(out[v]) == len(inc[v]) == 3 for v in V)
    alphabet = "0123456789abcdefghijklmnopqrstuv"
    code = "".join(alphabet[sum(1 << j for j, y in enumerate(N[x]) if y in out[x])]
                   for x in V)
    return defect, code, witness

for k in range(4):
    keys = sorted(s for s in X if len(s) == k and s in Y)
    ends, total = [], 0
    for s in keys:
        total += len(X[s]) * len(Y[s])
        ends.append(total)
    pick = Random(932401 + k)
    sample, seen = [], set()
    while len(sample) < 16:
        z = pick.randrange(total)
        i = bisect_right(ends, z)
        s = keys[i]
        a, b = divmod(z - (ends[i - 1] if i else 0), len(Y[s]))
        t, u = X[s][a], Y[s][b]
        key = orbit(t, u)
        if key not in seen:
            seen.add(key)
            sample.append((t, u))
    hist, record = Counter(), None
    for j, (t, u) in enumerate(sample):
        ans = minimize(t, u, Random(194707 + 16 * k + j))
        if ans is None:
            continue
        d, code, cert = ans
        hist[d] += 1
        if record is None or d < record[0]:
            record = (d, j, code, len(cert), t, u)
        if d == 0:
            print("ZERO: adjacency code, then (tail,head,separator pair)", code, cert, flush=True)
    print("overlap", k, "compatible labeled pairs", total, "sampled", len(sample),
          "passed", sum(hist.values()), "defect histogram", sorted(hist.items()),
          "best (defect,index,code,arcs,exits,entries)", record, flush=True)
```
