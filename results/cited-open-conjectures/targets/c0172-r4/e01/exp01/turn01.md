```python
from functools import cache
from itertools import combinations
from math import comb
from pysat.solvers import Minisat22

@cache
def triangulations(a, b):
    if b - a == 1:
        return ((),)
    # The unique triangle on the distinguished side (a,b) determines k.
    return tuple(
        tuple(sorted(left + right + ((a, k, b),)))
        for k in range(a + 1, b)
        for left in triangulations(a, k)
        for right in triangulations(k, b)
    )

colors = range(4)
pairs = tuple(combinations(colors, 2))

def check_instance(n, faces, marked):
    adj = [set() for _ in range(n + len(marked))]
    for face in faces:
        for u, v in combinations(face, 2):
            adj[u].add(v)
            adj[v].add(u)
    uncovered = tuple(v for v in range(n) if len(adj[v]) >= 3
                      and not any(v in face for face in marked))
    for w, face in enumerate(marked, n):
        for v in face:
            adj[w].add(v)
            adj[v].add(w)
    assert sum(map(len, adj)) == 2 * (2*n - 3 + 3*len(marked))

    x = lambda v, c: 4*v + c + 1
    cnf = []
    for v, neighbors in enumerate(adj):
        cnf.append([x(v, c) for c in colors])
        cnf.extend([[-x(v, c), -x(v, d)] for c, d in pairs])
        if len(neighbors) == 2:
            u, w = sorted(neighbors)
            cnf.extend([[-x(u, c), -x(w, c)] for c in colors])
        else:
            assert len(neighbors) >= 3
            for forbidden in pairs:
                cnf.append([x(u, c) for u in sorted(neighbors)
                            for c in colors if c not in forbidden])
    with Minisat22(bootstrap_with=cnf) as solver:
        if not solver.solve():
            boundary = {tuple(sorted((i, (i+1) % n))) for i in range(n)}
            diagonals = {e for f in faces for e in combinations(f, 2)} - boundary
            print("UNSAT candidate: n =", n, "diagonals =", sorted(diagonals),
                  "marked =", marked, flush=True)
            raise SystemExit
        positive = {lit for lit in solver.get_model() if lit > 0}
    assignment = [tuple(c for c in colors if x(v, c) in positive)
                  for v in range(len(adj))]
    assert all(len(entry) == 1 for entry in assignment)
    phi = tuple(entry[0] for entry in assignment)
    counts = tuple(len({phi[u] for u in neighbors}) for neighbors in adj)
    assert all(s >= min(len(neighbors), 3) for s, neighbors in zip(counts, adj))
    return uncovered, phi, counts

for n in range(7, 11):
    f = n - 2
    catalan = comb(2*f, f) // (f+1)
    labelled = set(triangulations(0, n-1))
    assert len(labelled) == catalan
    group = [tuple((r + sign*i) % n for i in range(n))
             for r in range(n) for sign in (1, -1)]
    seen = set()
    weighted = [0] * (f+1)
    shapes = sat = uncovered_sat = 0
    sample = None
    for faces in sorted(labelled):
        if faces in seen:
            continue
        shapes += 1
        face_index = {face: i for i, face in enumerate(faces)}
        orbit, stabilizer = set(), []
        for g in group:
            image = [tuple(sorted(g[v] for v in face)) for face in faces]
            key = tuple(sorted(image))
            orbit.add(key)
            if key == faces:
                stabilizer.append(tuple(face_index[t] for t in image))
        assert not (orbit & seen) and orbit <= labelled
        assert len(orbit) * len(stabilizer) == 2*n
        seen.update(orbit)

        seen_masks = set()
        for mask in range(1 << f):
            if mask in seen_masks:
                continue
            indices = [i for i in range(f) if (mask >> i) & 1]
            mask_orbit = {sum(1 << p[i] for i in indices) for p in stabilizer}
            assert not (mask_orbit & seen_masks)
            seen_masks.update(mask_orbit)
            marked = tuple(faces[i] for i in indices)
            uncovered, phi, counts = check_instance(n, faces, marked)
            sat += 1
            uncovered_sat += bool(uncovered)
            weighted[len(marked)] += len(orbit) * len(mask_orbit)
            if n == 7 and sample is None and len(marked) == 1 and uncovered:
                sample = (faces, marked, uncovered, phi, counts)
        assert len(seen_masks) == 1 << f
    assert seen == labelled
    assert weighted == [catalan * comb(f, k) for k in range(f+1)]
    print(f"n={n} triangulation_orbits={shapes} marked_orbits_SAT={sat} "
          f"SAT_with_uncovered_degree_ge_3={uncovered_sat} "
          f"labelled_instances_covered={sum(weighted)}", flush=True)
    if sample:
        print("Example (faces, marked, uncovered, coloring, open-neighborhood counts):",
              sample, flush=True)
```
