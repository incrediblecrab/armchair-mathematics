```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
import networkx as nx

V = range(14)
C = (14, 15, 16, 17)
T = nx.Graph()
T.add_edges_from([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)] +
                 [(2 + i // 2, 6 + i) for i in range(8)])
E = [p for p in combinations(V, 2) if not T.has_edge(*p)]
idx = {p: i for i, p in enumerate(E)}
autos = list(nx.isomorphism.GraphMatcher(T, T).isomorphisms_iter())
actions = [[idx[tuple(sorted((g[u], g[v])))] for u, v in E] for g in autos]
assert len(autos) == 128 and len(E) == 78

def toggle(A, u, v):
    A[u] ^= 1 << v
    A[v] ^= 1 << u

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def path7(A, mask):
    def extend(v, unused, left):
        if not left:
            return (v,)
        for w in bits(A[v] & unused):
            tail = extend(w, unused ^ (1 << w), left - 1)
            if tail is not None:
                return (v,) + tail
        return None
    if mask.bit_count() >= 7:
        for v in bits(mask):
            p = extend(v, mask ^ (1 << v), 6)
            if p is not None:
                return p
    return None

def target(A):
    # Every possible center vertex needs three clique neighbors and seven path neighbors.
    for K in combinations((v for v in range(18) if A[v].bit_count() >= 10), 4):
        km = sum(1 << v for v in K)
        if any((A[v] & km).bit_count() != 3 for v in K):
            continue
        a, b, c, d = K
        p = path7(A, A[a] & A[b] & A[c] & A[d])
        if p is not None:
            return K, p
    return None

def repair(A, e):
    toggle(A, *e)
    witness = target(A)
    toggle(A, *e)
    return witness

base = [0] * 14
for u, v in T.edges:
    toggle(base, u, v)
full = (1 << 14) - 1
assert path7(base, full) is None
for e in E:
    toggle(base, *e)
    assert path7(base, full) is not None
    toggle(base, *e)
print("Benchmark: 6 + 56 + 13 = 75; T is P7-free and repairs all 78 nonedges.")

for d in range(4):
    seen = set()
    j_orbits = 0
    expected_radius = 0
    counts, orbits = Counter(), Counter()
    cross_hist, internal_fail_hist = Counter(), Counter()
    best_cross = best_all_four = None

    for added in combinations(range(78), d):
        if added in seen:
            continue
        images = [tuple(sorted(action[i] for i in added)) for action in actions]
        orbit = set(images)
        seen.update(orbit)
        j_orbits += 1
        stab = [g for g, image in zip(autos, images) if image == added]
        J = base.copy()
        for i in added:
            toggle(J, *E[i])

        eligible = []
        for v in V:
            ball = J[v] | (1 << v)
            for w in bits(J[v]):
                ball |= J[w]
            if ball == full:
                eligible.append(v)
        expected_radius += len(orbit) * len(eligible)**4

        seen_marks = set()
        for marks in combinations_with_replacement(eligible, 4):
            if marks in seen_marks:
                continue
            mo = {tuple(sorted(g[v] for v in marks)) for g in stab}
            seen_marks.update(mo)
            assignments = 24 // prod(factorial(n) for n in Counter(marks).values())
            weight = len(orbit) * len(mo) * assignments

            def tally(stage):
                counts[stage] += weight
                orbits[stage] += 1

            tally("radius")
            marked = sum(1 << v for v in set(marks))
            if path7(J, full ^ marked) is not None:
                continue
            tally("hits_every_P7")

            A = J.copy() + [0] * 4
            for u, v in combinations(C, 2):
                toggle(A, u, v)
            for c in C:
                for v in V:
                    toggle(A, c, v)
            deleted = tuple(zip(C, marks))
            for e in deleted:
                toggle(A, *e)
            assert sum(a.bit_count() for a in A) == 2 * (71 + d)
            if target(A) is not None:
                continue
            tally("target_free")
            cross = {e: repair(A, e) for e in deleted}
            r = sum(w is not None for w in cross.values())
            cross_hist[r] += weight
            desc = (tuple(E[i] for i in added), marks)
            if best_cross is None or r > best_cross[0]:
                best_cross = (r, desc, [e for e, w in cross.items() if w is None])
            if r != 4:
                continue
            tally("four_cross_repairs")
            internal = {e: repair(A, e) for i, e in enumerate(E) if i not in added}
            fails = [e for e, w in internal.items() if w is None]
            internal_fail_hist[len(fails)] += weight
            if best_all_four is None or len(fails) < best_all_four[0]:
                best_all_four = (len(fails), desc, fails)
            if not fails:
                tally("saturated")
                print("COUNTEREXAMPLE: (added edges, marks for centers 14..17) =", desc,
                      "edges =", 71+d, "repair witnesses =", cross | internal)

    assert len(seen) == comb(78, d)
    assert counts["radius"] == expected_radius
    assert sum(cross_hist.values()) == counts["target_free"]
    assert sum(internal_fail_hist.values()) == counts["four_cross_repairs"]
    stages = ("radius", "hits_every_P7", "target_free", "four_cross_repairs", "saturated")
    print("added =", d, "edges =", 71+d, "J orbits =", j_orbits,
          "labeled hosts before filters =", comb(78, d)*14**4)
    print("stage: (orbits, labeled hosts) =", {s: (orbits[s], counts[s]) for s in stages})
    print("cross repairs: labeled hosts =", dict(sorted(cross_hist.items())))
    print("failed internal repairs after four cross repairs: labeled hosts =",
          dict(sorted(internal_fail_hist.items())))
    print("best cross result (repairs, construction, failed cross edges) =", best_cross)
    print("best four-repair result (failure count, construction, failed internal edges) =",
          best_all_four, flush=True)
```
