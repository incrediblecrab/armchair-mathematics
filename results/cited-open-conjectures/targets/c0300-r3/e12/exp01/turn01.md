```python
from itertools import product

# Exact pruning before the trace LP. In either tight core, every maximum
# independent set M satisfies |M intersect N[S]| >= |S| for independent S:
# otherwise (M minus N[S]) union S is larger. Averaging the core's known
# 3/8-marginal certificate gives 3|N[S]| >= 8|S|.
#
# An external-degree profile a records how many edges leave the overlap at
# each vertex on one side. Even if all their outside endpoints are distinct,
# |N_core[S]| <= |N_overlap[S]| + sum(a[v] for v in S).
# Thus failing this integer test excludes every realization of the profile.

def test(kind, n):
    cycle = kind == "C"
    edges = [(v, v + 1) for v in range(n - 1)]
    if cycle:
        edges.append((n - 1, 0))
    adj = [set() for _ in range(n)]
    for v, w in edges:
        adj[v].add(w)
        adj[w].add(v)
    cap = [3 - len(neighbors) for neighbors in adj]

    tests = []
    for mask in range(1, 1 << n):
        s = tuple(v for v in range(n) if mask >> v & 1)
        if any(v in s and w in s for v, w in edges):
            continue
        closed = set(s).union(*(adj[v] for v in s))
        tests.append((len(s), s, len(closed)))
    tests.sort()
    maxsize = max(t[0] for t in tests)
    first_failure = {}
    for a in product(*(range(c + 1) for c in cap)):
        first_failure[a] = next(
            (k for k, s, h in tests if 3 * (h + sum(a[v] for v in s)) < 8 * k),
            maxsize + 1,
        )

    # Both orientations for paths, all rotations/reflections for cycles.
    perms = ([tuple(range(n)), tuple(reversed(range(n)))] if not cycle else
             [tuple((i + sign*v) % n for v in range(n))
              for i in range(n) for sign in (-1, 1)])
    seen = set()
    raw = [0] * (maxsize + 1)
    orbits = [0] * (maxsize + 1)
    last = []
    slots = [[(i, j) for i in range(c + 1) for j in range(c + 1 - i)]
             for c in cap]
    for pair in product(*slots):
        if pair in seen:
            continue
        swapped = tuple((j, i) for i, j in pair)
        orbit = {tuple(p[v] for v in perm) for p in (pair, swapped) for perm in perms}
        seen.update(orbit)
        a, b = zip(*pair)
        stop = min(first_failure[a], first_failure[b])
        for r in range(stop):
            raw[r] += len(orbit)
            orbits[r] += 1
        if n == 8 and cycle and stop >= 4:
            last.append((a, b, stop))
    assert raw[0] == len(seen)
    print(f"{kind}{n}: labeled={raw}; symmetry_orbits={orbits}")
    if last:
        print("C8 representatives surviving all tests of size <= 3",
              "(a, b, first failing size):", last)
    return orbits[-1]

print("Entry r counts subcubic profile pairs surviving every independent S of size <= r.")
print("Orbit counts quotient by simultaneous overlap automorphisms and exchange of cores.")
remaining = sum(test(kind, n) for kind in ("P", "C") for n in range(4, 9))
print("Profile orbits remaining for host realization, planarity, and trace LP:", remaining)
```
