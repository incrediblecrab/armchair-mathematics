```python
from itertools import permutations, combinations
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

X, Y, Z = tuple(range(9)), tuple(range(9, 18)), tuple(range(18, 21))
V = tuple(range(21))
ALL = (1 << 21) - 1
deletions = [(s, sum(1 << i for i in s))
             for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 232

def forest(p, shift):
    # Local tail order: leaf at d, other leaf at d, c, a.
    # Local head order: leaf at a, other leaf at a, b, d.
    pos = {1: 0, 2: 2, 3: 3}
    xs, ys = iter(X), iter(Y)
    edges = []
    for i in range(3):
        t = [Z[i] if j == pos[i + 1] else next(ys) for j in range(4)]
        h = [Z[(i + shift) % 3] if j == pos[p[i]] else next(xs)
             for j in range(4)]
        edges.extend((t[r], h[c]) for r, c in
                     ((3, 2), (2, 2), (2, 3), (3, 0), (3, 1), (0, 3), (1, 3)))
    assert len(set(edges)) == 21 and all(u != v for u, v in edges)
    return edges

def adjacency(edges):
    a, b = [0] * 21, [0] * 21
    for u, v in edges:
        a[u] |= 1 << v
        b[v] |= 1 << u
    return a, b

def reach(a, root, alive):
    seen = todo = 1 << root
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = a[bit.bit_length() - 1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def test(p, shift):
    H = forest(p, shift)
    hi = {e: i for i, e in enumerate(H)}
    pool = IDPool()
    with Solver(name="g4") as sat:
        def equals(lits, k):
            sat.append_formula(CardEnc.equals(lits=lits, bound=k, vpool=pool,
                                              encoding=EncType.seqcounter).clauses)

        unknown, support, interiors = {}, [[] for _ in H], []
        for reverse, reg in ((False, Y), (True, X)):
            rows = reg + Z
            def arc(r, j):
                return (j, r) if reverse else (r, j)

            heavy = [[j for j in V if arc(r, j) in hi] for r in rows]
            demand = [4 - len(js) for js in heavy]
            assert sum(demand) == 27
            light = {}
            for i, r in enumerate(rows):
                for j in reg:
                    if r != j:
                        e = arc(r, j)
                        assert e not in hi and e not in unknown
                        light[r, j] = unknown[e] = pool.id()
                equals([light[r, j] for j in reg if r != j], demand[i])
            for j in reg:
                equals([light[r, j] for r in rows if r != j], 3)
            interiors.append((reg, rows, light))

            # Enumerate pure L in D, then pure R as L in the transpose.
            # A heavy head outside L can be lost exactly when covered once.
            hn = [sum(1 << j for j in js) for js in heavy]
            union, twice, vertices = ([0] * 4096 for _ in range(3))
            regmask = sum(1 << j for j in reg)
            for m in range(1, 4096):
                b = m & -m
                i, prev = b.bit_length() - 1, m ^ b
                union[m] = union[prev] | hn[i]
                twice[m] = twice[prev] | (union[prev] & hn[i])
                L = vertices[m] = vertices[prev] | (1 << rows[i])
                hb = union[m] & ~L
                unique = hb & ~twice[m]
                if not unique or hb.bit_count() > 3:
                    continue
                chosen = [i for i in range(12) if m >> i & 1]
                marked = [hi[arc(rows[i], j)] for i in chosen for j in heavy[i]
                          if unique >> j & 1]
                outside = [j for j in reg if not L >> j & 1]
                need = sum(demand[i] for i in chosen)
                # Heavy boundary and light boundary are disjoint. Before
                # deleting the marked edge their total size must be three.
                for extra in combinations(outside, 3 - hb.bit_count()):
                    allowed = (L & regmask) | sum(1 << j for j in extra)
                    if need > 3 * allowed.bit_count() or any(
                        demand[i] > (allowed & ~(1 << rows[i])).bit_count()
                        for i in chosen
                    ):
                        continue
                    w = pool.id()
                    for j in outside:
                        lits = [light[rows[i], j] for i in chosen]
                        if j in extra:
                            sat.add_clause([-w] + lits)
                        else:
                            for q in lits:
                                sat.add_clause([-w, -q])
                    for ei in marked:
                        support[ei].append(w)

        assert sat.solve(), "infeasible degree margins before requiring witnesses"
        demands = []
        for ws in support:
            d = pool.id()
            demands.append(d)
            sat.add_clause([-d] + ws)
        single = [i for i, d in enumerate(demands)
                  if sat.solve(assumptions=[d])]
        joint = sat.solve(assumptions=demands)
        print("placement", p, shift, "individually", len(single),
              "unsupported_edges", [H[i] for i in range(21) if i not in single],
              "joint_before_connectivity", joint, flush=True)
        if not joint:
            core = set(sat.get_core())
            print("  jointly_incompatible_edges",
                  [H[i] for i, d in enumerate(demands) if d in core], flush=True)
            return "NO-JOINT"

        rounds = 0
        while True:
            positive = {x for x in sat.get_model() if x > 0}
            E = set(H) | {e for e, v in unknown.items() if v in positive}
            a, b = adjacency(E)
            assert all(a[u].bit_count() == (3 if u in X else 4) and
                       b[u].bit_count() == (3 if u in Y else 4) for u in V)
            assert len(E) == 75
            cuts, passed, transcript = set(), [0, 0, 0], []
            for s, sm in deletions:
                alive = ALL ^ sm
                root = (alive & -alive).bit_length() - 1
                fw, bw = reach(a, root, alive), reach(b, root, alive)
                transcript.append((s, fw, bw))
                passed[len(s)] += (fw == bw == alive)
                for L, R in ((fw, alive ^ fw), (alive ^ bw, bw)):
                    if not L or not R:
                        continue
                    assert not any((L >> u & 1) and (R >> v & 1) for u, v in H)
                    cuts.add(tuple(q for (u, v), q in unknown.items()
                                   if (L >> u & 1) and (R >> v & 1)))
            if not cuts:
                assert passed == [1, 21, 210]
                cert = {}
                for u, v in sorted(E):
                    ar = a.copy()
                    ar[u] ^= 1 << v
                    for s, sm in deletions:
                        if sm & ((1 << u) | (1 << v)):
                            continue
                        if not reach(ar, u, ALL ^ sm) >> v & 1:
                            cert[u, v] = s
                            break
                assert len(cert) == 75 and all(len(s) == 2 for s in cert.values())
                print("  COUNTEREXAMPLE successor_masks", a,
                      "deletions_passed", passed, "deletion_trace_sha256",
                      sha256(repr(transcript).encode()).hexdigest(),
                      "heavy_separators", [(e, cert[e]) for e in H], flush=True)
                return "COUNTEREXAMPLE"
            for c in cuts:
                sat.add_clause(list(c))
            if rounds == 0:
                # Any nonempty U of ordinary columns has at least three
                # distinct predecessors outside U, in this orientation:
                # the nine opposite ordinary vertices cannot send into U.
                for reg, rows, light in interiors:
                    for m in range(1, 1 << 9):
                        U = {reg[j] for j in range(9) if m >> j & 1}
                        sources = []
                        for r in rows:
                            if r in U:
                                continue
                            v = pool.id()
                            sources.append(v)
                            sat.add_clause([-v] + [light[r, j] for j in sorted(U)])
                        sat.append_formula(CardEnc.atleast(
                            lits=sources, bound=3, vpool=pool,
                            encoding=EncType.seqcounter).clauses)
            rounds += 1
            if not sat.solve(assumptions=demands):
                print("  no_strong_joint_realization; separation_rounds", rounds,
                      flush=True)
                return "JOINT-BUT-NOT-STRONG"

summary = []
for p in permutations((1, 2, 3)):
    for shift in (1, 2):
        result = test(p, shift)
        summary.append((p, shift, result))
print("FINAL", summary)
```
