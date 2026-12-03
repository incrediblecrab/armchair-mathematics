```python
from itertools import combinations, permutations, product
from collections import defaultdict, deque
from threading import Timer
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Solver

def inclusion_minimal(sets):
    kept = []
    for s in sorted(set(sets), key=lambda x: (len(x), tuple(sorted(x)))):
        if not any(t <= s for t in kept):
            kept.append(s)
    return kept

def certificate(n, arcs, avoid):
    V = set(range(n))
    out = [{v for u, v in arcs if u == i} for i in range(n)]
    inc = [{u for u, v in arcs if v == i} for i in range(n)]
    deg = [(len(inc[i]), len(out[i])) for i in range(n)]
    assert not avoid or (3, 3) not in deg

    def tree(adj, live, root, skip=None):
        p = {root: root}
        q = deque([root])
        while q:
            u = q.popleft()
            for v in sorted(adj[u] & live):
                if v not in p and (u, v) != skip:
                    p[v] = u
                    q.append(v)
        return p

    def mask(s):
        return sum(1 << x for x in s)

    trees, sole = [], {}
    for k in range(3):
        for S in combinations(range(n), k):
            live = V.difference(S)
            root = min(live)
            pp = [tree(a, live, root) for a in (out, inc)]
            assert all(set(p) == live for p in pp)
            trees.append((mask(S), *(''.join(format(p[v], 'x') for v in sorted(live))
                                      for p in pp)))
            for e in sorted(arcs - sole.keys()):
                u, v = e
                if u not in live or v not in live:
                    continue
                X = set(tree(out, live, u, e))
                if v not in X:
                    assert {(a, b) for a in X for b in out[a] & (live-X)} == {e}
                    sole[e] = (mask(S), mask(X))
    assert set(sole) == arcs
    if avoid:
        print("OUT_MASKS", [mask(s) for s in out])
        print("DEGREES_IN_OUT", deg)
        print("TREES (S mask, forward parents, reverse parents); hex digits in surviving label order, root self", trees)
        print("SOLE (tail,head,S mask,X mask)", [(*e, *sole[e]) for e in sorted(arcs)])
    else:
        print("control verified: arcs/deletions/critical/(3,3) vertices",
              len(arcs), len(trees), len(sole), deg.count((3, 3)), flush=True)

def experiment(lengths):
    paths, n = [], 2
    for l in lengths:
        paths.append([0, *range(n, n+l-1), 1])
        n += l-1
    edges = [e for p in paths for e in zip(p, p[1:])]
    core = set(edges) | {(v, u) for u, v in edges}
    pool = IDPool()
    chord = {(u, v): pool.id() for u in range(n) for v in range(n)
             if u != v and (u, v) not in core}

    # For each ordered cut count the undirected core edges across it.
    # Each such edge contributes precisely one outward core arc.
    full = (1 << n)-1
    masks = np.arange(full+1, dtype=np.int32)
    boundary = np.zeros_like(masks)
    for i, (u, v) in enumerate(edges):
        boundary |= (((masks >> u) ^ (masks >> v)) & 1) << i
    positive, witnesses = [], defaultdict(list)
    nsets = zero = one = 0
    for k in range(3):
        for S in combinations(range(n), k):
            nsets += 1
            s = sum(1 << v for v in S)
            live = full ^ s
            live_edges = sum(1 << i for i, (u, v) in enumerate(edges)
                             if u not in S and v not in S)
            b = boundary & live_edges
            good = ((masks & s) == 0) & (masks != 0) & (masks != live) & ((b & (b-1)) == 0)
            for x0 in masks[good]:
                x = int(x0)
                y = live ^ x
                bit = int(b[x])
                nontrivial = min(x.bit_count(), y.bit_count()) >= 2
                if bit:
                    one += 1
                    if not nontrivial:
                        continue
                F = frozenset(i for (u, v), i in chord.items() if x >> u & 1 and y >> v & 1)
                if not bit:
                    zero += 1
                    positive.append(F)
                    if nontrivial:
                        for e, i in chord.items():
                            if i in F:
                                witnesses[e].append(F - {i})
                else:
                    u, v = edges[bit.bit_length()-1]
                    e = (u, v) if x >> u & 1 else (v, u)
                    witnesses[e].append(F)

    possible = frozenset().union(*positive)
    pos = inclusion_minimal(positive)
    cnf = [sorted(C) for C in pos] + [[-i] for i in chord.values() if i not in possible]
    rows = [frozenset(i for (u, _), i in chord.items() if u == v and i in possible)
            for v in range(n)]
    cols = [frozenset(i for (_, u), i in chord.items() if u == v and i in possible)
            for v in range(n)]
    threshold = [4 - sum(a == u for a, _ in core) for u in range(n)]
    high = []
    for Ls in (rows, cols):
        hs = []
        for v, L in enumerate(Ls):
            h = pool.id()
            hs.append(h)
            t = threshold[v]
            assert t in (1, 2) and len(L) >= t
            for sub in combinations(sorted(L), t):
                cnf.append([h, *(-a for a in sub)])
            for omit in combinations(sorted(L), t-1):
                cnf.append([-h, *sorted(L.difference(omit))])
        high.append(hs)
    ho, hi = high
    avoid = pool.id()
    cnf.extend([[-avoid, ho[v], hi[v]] for v in range(n)])

    # A singleton side witnesses an arc exactly when its corresponding
    # endpoint degree is <=3. All other witnesses forbid an explicit chord set.
    silent = {}
    alternatives = [0, 0]
    for e in sorted(core | chord.keys()):
        u, v = e
        if e not in core and chord[e] not in possible:
            continue
        options = [-ho[u], -hi[v]]
        if e in chord:
            options.append(-chord[e])
        keep = inclusion_minimal(F & possible for F in witnesses[e])
        for F in keep:
            if len(rows[u] - F) < threshold[u] or len(cols[v] - F) < threshold[v]:
                continue
            if any(C <= F for C in pos):
                continue
            if F not in silent:
                z = silent[F] = pool.id()
                cnf.extend([[-z, -a] for a in sorted(F)])
                for w in range(n):
                    if len(rows[w] - F) < threshold[w]:
                        cnf.append([-z, -ho[w]])
                    if len(cols[w] - F) < threshold[w]:
                        cnf.append([-z, -hi[w]])
            options.append(silent[F])
            alternatives[int(e in core)] += 1
        cnf.append(options)

    # Lex-maximal degree flags under actual theta symmetries and arc reversal.
    orig = [h[v] for v in range(n) for h in high]
    for perm in permutations(range(3)):
        if any(lengths[j] != lengths[perm[j]] for j in range(3)):
            continue
        for flip, rev in product(range(2), repeat=2):
            img = {}
            for j, p in enumerate(paths):
                target = paths[perm[j]][::-1] if flip else paths[perm[j]]
                img.update(zip(p, target))
            other = [high[d ^ rev][img[v]] for v in range(n) for d in range(2)]
            prev = None
            for a, b1 in zip(orig, other):
                if a == b1:
                    continue
                guard = [-prev] if prev is not None else []
                cnf.append(guard + [a, -b1])
                z = pool.id()
                cnf.extend([guard + [a, z], guard + [-b1, z]])
                prev = z

    print("THETA", lengths, "n/core/chords/S/zero-core cuts/one-core cuts",
          n, len(core), len(chord), nsets, zero, one,
          "minimal positive clauses", len(pos), "nontrivial alternatives chord/core",
          alternatives, "CNF vars/clauses", pool.top, len(cnf), flush=True)
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        for goal, secs in ((False, 4), (True, 85)):
            timer = Timer(secs, solver.interrupt)
            timer.start()
            try:
                ans = solver.solve_limited(assumptions=[avoid if goal else -avoid],
                                           expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                solver.clear_interrupt()
            print("RESULT", lengths, "target" if goal else "control",
                  {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[ans],
                  "conflicts", solver.accum_stats()["conflicts"], flush=True)
            if ans is True:
                selected = set(solver.get_model())
                arcs = core | {e for e, i in chord.items() if i in selected}
                certificate(n, arcs, goal)
                if goal:
                    return True
            if not goal and ans is False:
                raise AssertionError("Unexpected infeasible control")
    return False

for triple in ((4, 4, 5), (4, 5, 5), (5, 5, 5)):
    if experiment(triple):
        break
```
