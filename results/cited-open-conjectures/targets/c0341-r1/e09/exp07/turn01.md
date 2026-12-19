```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, deque
from hashlib import sha256
from time import monotonic
import networkx as nx

V = range(16)
E = sorted({tuple(sorted((j, (j+d) % 14))) for j in range(14) for d in (1, 2)}
           | {(j, 14+j%2) for j in range(14)})
assert len(E) == 42 and nx.check_planarity(nx.Graph(E))[0]
triangles = [tuple(E.index(e) for e in combinations(t, 2))
             for t in combinations(V, 3) if all(e in E for e in combinations(t, 2))]

# Dihedral ring symmetries (odd shifts exchange poles), and label complementation.
perms = [[(r+h*j) % 14 for j in range(14)] + [14+(r%2), 15-(r%2)]
         for r in range(14) for h in (1, -1)]
seen, reps = set(), []
for m in range(65536):
    if m not in seen:
        orb = {sum(((m >> j) & 1) << p[j] for j in V) for p in perms}
        orb |= {65535 ^ a for a in orb}
        assert not seen.intersection(orb)
        seen.update(orb)
        reps.append((m, len(orb)))
assert len(seen) == 65536

# A stronger feasibility certificate: actually assign three of seven colors.
C = [sum(1 << i for i in t) for t in combinations(range(7), 3)]
F = (1 << len(C)) - 1
allow = [[sum(1 << j for j, b in enumerate(C) if (a & b).bit_count() <= cap)
          for a in C] for cap in range(4)]
# Verify the endpoint rule directly by exact Boolean powers of disjointness.
reach = [1 << i for i in range(len(C))]
for length in range(1, 8):
    nxt = []
    for z in reach:
        q = 0
        while z:
            bit = z & -z
            z ^= bit
            q |= allow[0][bit.bit_length()-1]
        nxt.append(q)
    reach = nxt
    if length % 2:
        assert reach == allow[(length-1)//2]

@lru_cache(maxsize=100000)
def supported(cap, z):
    if z == F or (cap == 2 and z & (z-1)):
        return F
    out = 0
    while z and out != F:
        bit = z & -z
        z ^= bit
        out |= allow[cap][bit.bit_length()-1]
    return out

def instance(m):
    U = [[] for _ in V]
    for u, v in E:
        if ((m >> u) ^ (m >> v)) & 1:
            U[u].append(v)
            U[v].append(u)
    D = []
    for u in V:
        d = [99]*16
        d[u] = 0
        q = deque([u])
        while q:
            v = q.popleft()
            for t in U[v]:
                if d[t] == 99:
                    d[t] = d[v]+1
                    q.append(t)
        D.append(d)
    caps = []
    for u, v in E:
        d = D[u][v]
        cap = 0 if v in U[u] else 3 if d == 2 else 2 if d == 4 else 1
        if cap:
            assert d == 99 or (d >= 2 and d % 2 == 0)
            assert d + 2*cap+1 >= 9
        caps.append(cap)
    # An odd cycle uses an odd number of like-label paths. Three cost >=9;
    # the single-path case was checked above. A triangle attains nine.
    assert min(sum(2*caps[i]+1 for i in t) for t in triangles) == 9
    return caps

class Budget(Exception):
    pass

def color(caps, limit):
    adj = [[] for _ in V]
    for (u, v), t in zip(E, caps):
        if t < 3:
            adj[u].append((v, t))
            adj[v].append((u, t))
    priority = [sum((8, 3, 1)[t] for _, t in a) for a in adj]
    dom = [F]*16
    units = [e for e, t in zip(E, caps) if t == 0]
    if units:
        u, v = max(units, key=lambda e: sum(priority[j] for j in e))
        dom[u], dom[v] = 1 << C.index(7), 1 << C.index(56)
        start = [u, v]
    else:
        u = max(V, key=priority.__getitem__)
        dom[u] = 1 << C.index(7)
        start = [u]
    nodes = 0
    def dfs(d, q):
        nonlocal nodes
        nodes += 1
        if nodes > limit:
            raise Budget
        while q:
            u = q.pop()
            for v, t in adj[u]:
                x = d[v] & supported(t, d[u])
                if not x:
                    return None
                if x != d[v]:
                    d[v] = x
                    q.append(v)
        u = min((i for i in V if d[i] & (d[i]-1)),
                key=lambda i: (d[i].bit_count(), -priority[i]), default=None)
        if u is None:
            return [C[x.bit_length()-1] for x in d]
        z = d[u]
        while z:
            bit = z & -z
            z ^= bit
            dd = d.copy()
            dd[u] = bit
            ans = dfs(dd, [u])
            if ans is not None:
                return ans
        return None
    try:
        sol = dfs(dom, start)
        return ("colored" if sol is not None else "no_integral"), sol, nodes
    except Budget:
        return "budget", None, nodes

print("orbits", len(reps), "core triangles", len(triangles), flush=True)
counts, labeled = Counter(), Counter()
unresolved, example = [], None
digest = sha256()
started = monotonic()
for idx, (m, size) in enumerate(reps):
    caps = instance(m)
    status, sets, nodes = color(caps, 2500)
    counts[status] += 1
    labeled[status] += size
    if status != "colored":
        unresolved.append((m, status))
    else:
        assert all(s.bit_count() == 3 and 0 <= s < 128 for s in sets)
        assert all((sets[u] & sets[v]).bit_count() <= t for (u, v), t in zip(E, caps))
        digest.update(m.to_bytes(2, "little") + bytes(sets))
        profile = tuple(caps.count(i) for i in range(4))
        score = (min(profile), profile[0], -m)
        if example is None or score > example[0]:
            example = (score, hex(m), profile, sets)
    if monotonic()-started > 240:
        break
print("processed", idx+1, "of", len(reps), "orbit counts", dict(counts),
      "labeled counts", dict(labeled), "last mask", hex(m))
print("unresolved:", [(hex(m), st) for m, st in unresolved])
print("sample (score, label mask, counts for lengths 1/3/5/7, terminal color masks):", example)
print("verified certificate digest:", digest.hexdigest())
```
