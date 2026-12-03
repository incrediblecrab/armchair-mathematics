```python
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import gzip
import json
import tempfile
import time

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="c8-interface-"))
D8 = [tuple((r + s*i) % 8 for i in range(8)) for s in (1, -1) for r in range(8)]
outer = tuple((i, (i+1) % 8) for i in range(8))
seen = set()
disks = []
visits = Counter()

# Suppress degree-two interior vertices, retaining every thread length.
# The resulting key determines the abstract graph relative to its boundary.
def threads(n, ears):
    adj = [[] for _ in range(n)]
    for a, b in ears:
        adj[a].append(b)
        adj[b].append(a)
    terminals = list(range(8)) + [i for i in range(8, n) if len(adj[i]) != 2]
    label = {v: i for i, v in enumerate(terminals)}
    out = []
    for u in terminals:
        for v in adj[u]:
            p, x, length = u, v, 1
            while x not in label:
                a, b = adj[x]
                p, x = x, (a if b == p else b)
                length += 1
            assert x != u
            if u < x:
                out.append((label[u], label[x], length))
    return tuple(sorted(out))

def relabel(T, f):
    return tuple(sorted((min(f[a], f[b]), max(f[a], f[b]), l) for a, b, l in T))

@lru_cache(None)
def inner_perms(h):
    return list(permutations(range(8, 8+h)))

def rooted_key(T, boundary):
    h = max(7, max(b for a, b, l in T)) - 7
    return min(relabel(T, boundary + q) for q in inner_perms(h))

def record(n, edges, ops):
    T = threads(n, edges[8:])
    key = rooted_key(T, D8[0])
    if key in seen:
        return
    seen.update(rooted_key(T, f) for f in D8)
    chord = any(a < 8 and b < 8 and l == 1 for a, b, l in T)
    disks.append(dict(ops=ops, n=n, threads=key, chord=chord))

def parity_dist(adj, u):
    d = [999]*(2*len(adj))
    d[2*u] = 0
    q = deque([2*u])
    while q:
        x = q.popleft()
        for v in adj[x//2]:
            y = 2*v + 1 - (x & 1)
            if d[y] == 999:
                d[y] = d[x] + 1
                q.append(y)
    return d

def grow(n, faces, edges, ops, odd):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [parity_dist(adj, u) for u in range(n)]
    for fi, f in enumerate(faces):
        for i, u in enumerate(f):
            for j in range(i+1, len(f)):
                if not ops and (i != 0 or j > 4):
                    continue
                v = f[j]
                for length in range(1, min(5, 17-n)+1):
                    if length == 1 and v in adj[u]:
                        continue
                    d = dist[u][2*v + 1 - (length & 1)]
                    if d + length < 9:
                        continue
                    newodd = odd or d != 999
                    mid = tuple(range(n, n+length-1))
                    path = (u,) + mid + (v,)
                    E = edges + tuple(zip(path, path[1:]))
                    O = ops + ((u, v, length),)
                    visits[len(O), newodd] += 1
                    if newodd:
                        record(n+len(mid), E, O)
                    if len(O) < 3:
                        f1 = f[i:j+1] + mid[::-1]
                        f2 = f[j:] + f[:i+1] + mid
                        grow(n+len(mid), faces[:fi]+faces[fi+1:]+(f1, f2), E, O, newodd)

# Do not prune an embedding just because its abstract graph was recorded:
# different bounded faces can permit different subsequent paths.
grow(8, (tuple(range(8)),), outer, (), False)
print("disk counts (ears, has boundary chord):",
      sorted(Counter((len(d["ops"]), d["chord"]) for d in disks).items()), flush=True)
print("construction counts (ears, nonbipartite):", sorted(visits.items()), flush=True)

# Search the rational interface LP first for exact seven-atom solutions:
# each atom has mass 1/7 and each vertex occurs in precisely three atoms.
# A common boundary signature matches all 47 probabilities simultaneously.
K = [m for m in range(128) if m.bit_count() == 3]
idx = {m: i for i, m in enumerate(K)}
nbr = [[j for j, b in enumerate(K) if not a & b] for a in K]
ALL = (1 << len(K)) - 1
B = [m for m in range(256) if not m & (((m << 1) & 255) | (m >> 7))]
assert len(B) == 47

def signature(w):
    return tuple(sorted(sum(1 << i for i, x in enumerate(w) if K[x] & (1 << c))
                        for c in range(7)))

templates = {}
def walks(w):
    if len(w) == 8:
        if w[0] in nbr[w[-1]]:
            templates.setdefault(signature(w), w)
        return
    for v in nbr[w[-1]]:
        walks(w+(v,))

# Palette symmetry permits fixing both ends of the first edge.
walks((idx[7], idx[56]))
S = sorted(templates)
W = [templates[s] for s in S]
sid = {s: i for i, s in enumerate(S)}
assert all(m in B for s in S for m in s)

def move_mask(m, f):
    return sum(1 << f[i] for i in range(8) if m & (1 << i))

actions = []
for f in D8:
    mm = {m: move_mask(m, f) for m in B}
    actions.append([sid[tuple(sorted(mm[m] for m in s))] for s in S])

# R[l][a] is the exact set of possible other endpoints of a length-l path.
R = [[1 << a for a in range(len(K))]]
for l in range(1, max(l for d in disks for a, b, l in d["threads"])+1):
    row = []
    for a in range(len(K)):
        z = 0
        for b in nbr[a]:
            z |= R[-1][b]
        row.append(z)
    R.append(row)

@lru_cache(None)
def direct(a, b, l):
    return sum(1 << i for i, w in enumerate(W) if R[l][w[a]] & (1 << w[b]))

def extends(T, h, w):
    dom = [ALL]*h
    links = [[] for _ in range(h)]
    for a, b, l in T:
        if a < 8:
            dom[b-8] &= R[l][w[a]]
        else:
            links[a-8].append((b-8, l))
            links[b-8].append((a-8, l))
    def solve(ds, left):
        if not left:
            return True
        u = min(left, key=lambda x: ds[x].bit_count())
        rest = left - {u}
        z = ds[u]
        while z:
            bit = z & -z
            z -= bit
            a = bit.bit_length()-1
            nd = ds.copy()
            for v, l in links[u]:
                if v in rest:
                    nd[v] &= R[l][a]
            if solve(nd, rest):
                return True
        return False
    return solve(dom, set(range(h)))

@lru_cache(None)
def component_support(T):
    h = max(b for a, b, l in T)-7
    return sum(1 << i for i, w in enumerate(W) if extends(T, h, w))

def support(T):
    mask = (1 << len(S))-1
    inside = set()
    for a, b, l in T:
        if b < 8:
            mask &= direct(a, b, l)
        else:
            inside.add(b)
            if a >= 8:
                inside.add(a)
    while inside:
        comp = {min(inside)}
        while True:
            new = comp | {v for a, b, l in T if a >= 8 and (a in comp or b in comp)
                          for v in (a, b)}
            if new == comp:
                break
            comp = new
        inside -= comp
        ids = {x: 8+j for j, x in enumerate(sorted(comp))}
        part = tuple(sorted((ids.get(a, a), ids[b], l) for a, b, l in T if b in comp))
        mask &= component_support(part)
    return mask

for d in disks:
    d["support"] = support(d["threads"])
print("seven-atom boundary signatures:", len(S),
      "individually certified disks:", sum(bool(d["support"]) for d in disks), "/", len(disks))
cal, = [d for d in disks if len(d["ops"]) == 1]
print("calibration ear:", cal["ops"], "attained antipodal numerators over 7:",
      sorted({(K[w[0]] & K[w[4]]).bit_count() for i, w in enumerate(W)
              if cal["support"] & (1 << i)}))

@lru_cache(None)
def orientations(m):
    return tuple(sum(1 << p[i] for i in range(len(S)) if m & (1 << i)) for p in actions)

for name, group in [("induced C8", [d for d in disks if not d["chord"]]),
                    ("also allowing added boundary chords", disks)]:
    left = Counter(d["support"] for d in group)
    right = Counter()
    for m, freq in left.items():
        for z in orientations(m):
            right[z] += freq
    total = 16*len(group)**2
    unresolved = sum(f*g for a, f in left.items() for b, g in right.items() if not a & b)
    print(name, "ordered gluings before union odd-girth filter:", total,
          "exact full-interface witnesses:", total-unresolved,
          "need odd-girth rejection or general LP:", unresolved,
          "distinct support masks (left, oriented right):", (len(left), len(right)))

state = work / "census.json.gz"
with gzip.open(state, "wt", encoding="ascii") as fp:
    json.dump(dict(disks=disks, signatures=S, actions=actions, dihedral=D8), fp,
              separators=(",", ":"))
print("private census file:", state, "elapsed seconds:", round(time.monotonic()-start, 2))
```
