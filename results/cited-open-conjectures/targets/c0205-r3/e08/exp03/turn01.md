```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from math import comb

V = tuple(range(14))
T, L, R = V[:3], V[3:8], V[8:]
parts = (T, L, R)
region = {v: i for i, p in enumerate(parts) for v in p}
allowed = {(u, v) for u in V for v in V if u != v and
           not {region[u], region[v]} == {1, 2}}
def mask(xs):
    return sum(1 << x for x in xs)
TM = mask(T)
deletions = [mask(s) for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 106

def bag_table(private, arcs):
    vertices = T + private
    bm = mask(vertices)
    table = {}
    for deleted in {s & bm for s in deletions}:
        live = bm & ~deleted
        ts = TM & live
        adj = [0] * 14
        for v in vertices:
            adj[v] = (1 << v) & live
        for u, v in arcs:
            if (live >> u) & (live >> v) & 1:
                adj[u] |= 1 << v
        for v in vertices:
            for u in vertices:
                if adj[u] & (1 << v):
                    adj[u] |= adj[v]
        reached = 0
        for t in T:
            reached |= adj[t]
        ok = reached == live and all(adj[p] & ts for p in private if live & (1 << p))
        table[deleted] = (ok, tuple(adj[t] & ts for t in T))
    return bm, table

def bag_failures(arcs):
    # All terminal-to-terminal arcs belong to the five-private-vertex bag.
    left = {(u, v) for u, v in arcs if u not in R and v not in R}
    right = arcs - left
    assert all(u not in L and v not in L for u, v in right)
    lm, lt = bag_table(L, left)
    rm, rt = bag_table(R, right)
    failures = []
    for s in deletions:
        a, x = lt[lm & s]
        b, y = rt[rm & s]
        rel = [i | j for i, j in zip(x, y)]
        for t in T:
            for u in T:
                if rel[u] & (1 << t):
                    rel[u] |= rel[t]
        ts = TM & ~s
        if not (a and b and all(rel[t] == ts for t in T if ts & (1 << t))):
            failures.append(s)
    return failures

# A has outdegree 3 and indegree 4; B has the reverse degrees.
# Relabel inside each region. A matching orbit is determined by the
# multiset of ordered region pairs of its three disjoint arcs.
weights = Counter()
reps = {}
for a in range(4):
    for l in range(6):
        r = 7 - a - l
        if not 0 <= r <= 6:
            continue
        profile = (a, l, r)
        A = tuple(v for p, k in zip(parts, profile) for v in p[:k])
        B = tuple(v for v in V if v not in A)
        mult = comb(3, a) * comb(5, l) * comb(6, r)
        for tails in combinations(A, 3):
            for heads in permutations(B, 3):
                q = tuple(zip(tails, heads))
                if all(e in allowed for e in q):
                    key = (profile, tuple(sorted((region[u], region[v]) for u, v in q)))
                    weights[key] += mult
                    reps.setdefault(key, (A, B, q))

survivors = []
for key, (A, B, q) in reps.items():
    # A monotone upper bound: even include every legal same-class and heavy arc.
    host = {e for e in allowed if not (e[0] in A and e[1] in B)} | set(q)
    if not bag_failures(host):
        survivors.append((key, A, B, q, host))
print("type/matching orbits and labeled placements:", len(reps), sum(weights.values()))
print("passing the 106 unrestricted-host tests:", len(survivors),
      sum(weights[key] for key, *_ in survivors))

passed = 0
for key, A, B, q, host in survivors:
    print("surviving orbit:", key, "weight:", weights[key], "representative matching:", q)
    pool = sorted((u, v) for u, v in allowed if u in B and v in A)
    assert all(u in T or v in T for u, v in pool)
    by_sat = Counter()
    degree_ok = 0
    for f in combinations(pool, 10):
        d = [0] * 14
        for u, v in f:
            d[u] += 1
            d[v] += 1
        if max(d) > 4:
            continue
        degree_ok += 1
        # The split high-degree representation has just one copy per vertex here.
        parent = list(V)
        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for u, v in f:
            x, y = root(u), root(v)
            if x == y:
                break
            parent[x] = y
        else:
            by_sat[tuple(t for t in T if d[t] == 4)] += 1
    print("heavy placements, degree-capped, also forest:",
          comb(len(pool), 10), degree_ok, sum(by_sat.values()))
    for sat, count in sorted(by_sat.items()):
        # Saturated A terminals cannot receive from A; saturated B terminals
        # cannot send to B. The rest of the host still overestimates every completion.
        upper = {(u, v) for u, v in host
                 if not (v in sat and v in A and u in A)
                 and not (u in sat and u in B and v in B)}
        bad = bag_failures(upper)
        print(" saturated:", sat, "forests:", count, "failed deletion tests:", len(bad),
              "first S:", [v for v in V if bad and bad[0] & (1 << v)])
        if not bad:
            passed += weights[key] * count
print("labeled (type, matching, forest) placements not excluded before bag completion:", passed)
```
