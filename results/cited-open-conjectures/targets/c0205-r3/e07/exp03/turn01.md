```python
from collections import Counter, deque
from itertools import combinations
from random import Random
import gzip
import json
import tempfile

N = 19
V = range(N)
T = {16, 17, 18}
arms = [(0, 1, 2, 3, 4), (0, 5, 6, 7, 8, 9), (0, 10, 11, 12, 13, 14, 15)]
down = {e for arm in arms for e in zip(arm, arm[1:])}
returns = sorted((v, u) for arm in arms for i, v in enumerate(arm) for u in arm[:i])
contacts = sorted((u, v) for u in V for v in V if u != v and (u in T or v in T))
host = down | set(returns) | set(contacts)
assert (len(down), len(returns), len(contacts), len(host)) == (15, 46, 102, 163)

deletions = [s for k in range(4) for s in combinations(V, k)]
assert len(deletions) == 1160
# Bit i represents the exact deletion set deletions[i].
alive = [sum(1 << i for i, s in enumerate(deletions) if v not in s) for v in V]

def spread(A, u, cases, goal=None):
    seen = [0] * N
    pending = [0] * N
    seen[u] = pending[u] = cases
    q = deque([u])
    while q:
        x = q.popleft()
        fresh, pending[x] = pending[x], 0
        for y in A[x]:
            add = fresh & alive[y] & ~seen[y]
            if add:
                seen[y] |= add
                if y == goal and seen[y] == cases:
                    return seen
                if not pending[y]:
                    q.append(y)
                pending[y] |= add
    return seen

def verify_strong4(A):
    for u in V:
        seen = spread(A, u, alive[u])
        assert all(seen[v] == (alive[u] & alive[v]) for v in V)

def failure(A, u, v, certificate=False):
    # Before removing u->v, A is strongly 4-connected. For surviving
    # endpoints it suffices to find a replacement u->v path; when either
    # endpoint is deleted, the surviving graph is unchanged.
    A[u].remove(v)
    cases = alive[u] & alive[v]
    seen = spread(A, u, cases, goal=v)
    A[u].add(v)
    missing = cases & ~seen[v]
    if not missing:
        return None
    if not certificate:
        return True
    bit = missing & -missing
    S = deletions[bit.bit_length() - 1]
    U = [x for x in V if seen[x] & bit]
    W = set(V).difference(S, U)
    assert u in U and v in W
    assert [(x, y) for x in U for y in A[x] & W] == [(u, v)]
    return [u, v, list(S), U]

def rows_of(A):
    return [sum(1 << y for y in row) for row in A]

def graph_from_rows(rows):
    return [{y for y in V if row >> y & 1} for row in rows]

def arc_type(e):
    u, v = e
    if u in T:
        return "T->T" if v in T else "T->tree"
    if v in T:
        return "tree->T"
    return "down" if e in down else "return"

base = [{v for x, v in host if x == u} for u in V]
verify_strong4(base)
records = []
best = None

for seed in range(128):
    rng = Random(seed)
    R, C = returns.copy(), contacts.copy()
    rng.shuffle(R)
    rng.shuffle(C)
    order = R + C if seed % 2 == 0 else C + R
    A = [row.copy() for row in base]
    outd = list(map(len, A))
    ind = [sum(v in row for row in A) for v in V]

    for u, v in order:
        if outd[u] == 4 or ind[v] == 4:
            continue
        if (outd[u], ind[u]) == (5, 4) or (outd[v], ind[v]) == (4, 5):
            continue
        if failure(A, u, v) is None:
            A[u].remove(v)
            outd[u] -= 1
            ind[v] -= 1

    verify_strong4(A)
    assert all(min(i, o) >= 4 and (i, o) != (4, 4) for i, o in zip(ind, outd))
    removable, cuts = [], []
    for u in V:
        for v in sorted(A[u]):
            cut = failure(A, u, v, certificate=True)
            if cut is None:
                removable.append((u, v))
            else:
                cuts.append(cut)
    assert not (set(removable) & down)
    assert all((ind[u], outd[u]) == (4, 5) or (ind[v], outd[v]) == (5, 4)
               for u, v in removable)
    rec = dict(seed=seed, score=len(removable), arcs=sum(outd), rows=rows_of(A),
               removable=removable)
    records.append(rec)
    if best is None or rec["score"] < best["score"]:
        best = dict(**rec, degrees_in_out=list(zip(ind, outd)), critical_cuts=cuts)

for parity, label in enumerate(("returns-first", "contacts-first")):
    group = records[parity::2]
    print(label, "score:frequency", sorted(Counter(r["score"] for r in group).items()),
          "removable arc types pooled", dict(sorted(Counter(
              arc_type(e) for r in group for e in r["removable"]).items())))
print("minimum", best["score"], "attaining seeds",
      [r["seed"] for r in records if r["score"] == best["score"]])
for key in ("seed", "arcs", "rows", "degrees_in_out", "removable"):
    print("best", key, best[key])
print("best removable by type", dict(Counter(map(arc_type, best["removable"]))))
print("best critical arcs", len(best["critical_cuts"]))

A = graph_from_rows(best["rows"])
rev = [{u for u in V if v in A[u]} for v in V]

def bfs_parents(adj, S):
    root = next(x for x in V if x not in S)
    parent = [-2] * N
    parent[root] = -1
    q = deque([root])
    while q:
        u = q.popleft()
        for v in sorted(adj[u]):
            if v not in S and parent[v] == -2:
                parent[v] = u
                q.append(v)
    assert all((parent[v] == -2) == (v in S) for v in V)
    return parent

best["reachability_trees"] = [[s, bfs_parents(A, s), bfs_parents(rev, s)]
                              for s in deletions]

# Diagnose the ear-decomposition obstruction in the same best graph.
internal_redundant = []
for u, v in returns:
    if v not in A[u]:
        continue
    seen, q = {u}, deque([u])
    while q:
        x = q.popleft()
        for y in A[x]:
            if y not in T and y not in seen and (x, y) != (u, v):
                seen.add(y)
                q.append(y)
    if v in seen:
        internal_redundant.append((u, v))
print("best returns removable in D-T", internal_redundant)
print("of these, globally critical", sorted(set(internal_redundant) - set(best["removable"])))

with tempfile.NamedTemporaryFile(prefix="three-arm-k4-", suffix=".json.gz", delete=False) as f:
    with gzip.GzipFile(fileobj=f, mode="wb", mtime=0) as z:
        z.write(json.dumps(dict(arms=arms, terminals=sorted(T), runs=records, best=best),
                           separators=(",", ":")).encode())
    print("audit", f.name)
```
