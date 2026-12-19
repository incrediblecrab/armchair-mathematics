```python
from itertools import combinations, count, pairwise
from pysat.solvers import Minisat22

V = range(25)
pairs = list(combinations(V, 2))
edge_id = {e: k for k, e in enumerate(pairs, 1)}

def edge(i, j):
    return (i, j) if i < j else (j, i)

def blue(i, j):
    return edge_id[edge(i, j)]

def orientations(vertices):
    s = sorted(vertices)
    ranks = [0, 10, 1, 9, 2, 8, 3, 7, 4, 6, 5]
    assert len(s) == 11
    return tuple(s[i] for i in ranks), tuple(s[10-i] for i in ranks)

def sat_test(A, B, T):
    fresh = count(301).__next__
    cnf = []
    for C in (A, B):
        cnf.extend([-blue(i, j)] for i, j in combinations(C, 2))
        anchors = []
        for x in C:
            h = fresh()
            anchors.append(h)
            incidence = [blue(x, t) for t in T]
            cnf.extend([-h, -p] for p in incidence)
            cnf.append([h, *incidence])
        cnf.append(anchors)

    for x in A:
        for y in B:
            z = blue(x, y)
            shared = []
            for t in T:
                p, q, w = blue(x, t), blue(y, t), fresh()
                shared.append(w)
                cnf.extend(([-w, p], [-w, q], [-p, -q, w], [-w, -z]))
            cnf.append([z, *shared])

    for i, j, k in combinations(V, 3):
        cnf.append([-blue(i, j), -blue(j, k), -blue(i, k)])

    # A red i->j followed by an inward path j->k forces a longer path.
    prev = {(i, j): -blue(i, j) for i in V for j in V if i != j}
    for length in range(3, 12):
        curr = {}
        for i in V:
            for j in V:
                if abs(j-i) < length-1:
                    continue
                head = []
                if length < 11:
                    curr[i, j] = fresh()
                    head = [curr[i, j]]
                for k in range(min(i, j)+1, max(i, j)):
                    if (j, k) in prev:
                        cnf.append([blue(i, j), -prev[j, k], *head])
        prev = curr

    with Minisat22(bootstrap_with=cnf) as solver:
        sat = solver.solve()
        print("SAT result:", sat, "clauses:", len(cnf),
              "decisions:", solver.accum_stats()["decisions"])
        return sat

def check_obstruction(word, A, B):
    # Independent certificate using only actual eleven-subsets and triangles.
    red = set(combinations(A, 2)) | set(combinations(B, 2))
    forced_blue = set()

    def extend_clique(C, outsiders):
        assert len(C) == 10 and set(combinations(sorted(C), 2)) <= red
        for x in outsiders:
            assert x not in C
            for path in orientations([*C, x]):
                missing = {edge(i, j) for i, j in pairwise(path)} - red
                assert missing, ("already a red path", path)
                if len(missing) == 1:
                    forced_blue.update(missing)

    def red_neighborhood(hub, neighbors):
        assert all(edge(hub, x) in forced_blue for x in neighbors)
        red.update(combinations(sorted(neighbors), 2))

    if word in ("ABTAB", "ABATB"):
        extend_clique(B, range(10, 20))
        extend_clique(A, [9])
        hub, S = 9, [4, *range(10, 20)]
    else:
        extend_clique(B, range(10))
        red_neighborhood(24, range(10))
        extend_clique(list(range(10)), range(10, 25))
        hub, S = 0, list(range(10, 21))

    red_neighborhood(hub, S)
    path = orientations(S)[0]
    assert all(edge(i, j) in red for i, j in pairwise(path))
    print("Checked obstruction: hub", hub, "forced blue to", S,
          "forcing red traversal", path)

for word in ("ABTAB", "ABATB", "TABAB"):
    A, B, T = ([i for i in V if word[i//5] == c] for c in "ABT")
    print(word, flush=True)
    sat = sat_test(A, B, T)
    check_obstruction(word, A, B)
    assert not sat
```
