```python
from itertools import combinations
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose3

def experiment(n, width, show_core=False):
    V = tuple(range(1, n + 1))
    back = [(n - 3 + t, a) for t in (1, 2, 3) for a in range(1, t + 1)]
    forward = [(x, y) for x in V for y in range(x + 1, min(n, x + width) + 1)]
    edges = forward + back
    ins = {v: [e for e in edges if e[1] == v] for v in V}
    outs = {v: [e for e in edges if e[0] == v] for v in V}
    forced = set(back)
    for es in [*ins.values(), *outs.values()]:
        if len(es) == 3:
            forced.update(es)

    # A heavy-arc witness has a directed cycle on each side:
    # in L every vertex has an internal successor, and in R every vertex
    # has an internal predecessor, even accounting for S and the heavy arc.
    # Each such cycle contains one of the six backward arcs.
    core = []
    for b, a in back:
        for d, c in back:
            if len({a, b, c, d}) != 4:
                continue
            # b->a is inside L and d->c is inside R. Look for an
            # unavoidable crossing into c, whose indegree is exactly 3.
            crossing = next((e for e in ((b, c), (a, c))
                             if e in forced and len(ins[c]) == 3), None)
            core.append(((b, a), (d, c), crossing))
    assert core and all(crossing is not None for _, _, crossing in core)
    if show_core:
        print("Internal returns in L and R -> forced nonheavy crossing (1-based):")
        for l, r, crossing in core:
            print(l, r, "->", crossing)

    pool = IDPool()
    fresh = pool.id
    F = []
    E = {e: fresh() for e in edges}
    F.extend([[E[e]] for e in sorted(forced)])

    def degree(es):
        A = [E[e] for e in es]
        h = fresh()
        # degree >= 3, and h iff degree >= 4
        F.extend(list(T) for T in combinations(A, len(A) - 2))
        F.extend([-h, *T] for T in combinations(A, len(A) - 3))
        F.extend([h, *(-a for a in T)] for T in combinations(A, 4))
        return h

    hi = {v: degree(ins[v]) for v in V}
    ho = {v: degree(outs[v]) for v in V}
    F.extend([[hi[v], ho[v]] for v in V])

    for x, y in forward:
        if len(outs[x]) == 3 or len(ins[y]) == 3:
            continue
        g = fresh()
        cond = [E[x, y], ho[x], hi[y]]
        F.extend([[-g, a] for a in cond])
        F.append([g, *(-a for a in cond)])
        L, S, R = ({v: fresh() for v in V} for _ in range(3))
        for v in V:
            T = [L[v], S[v], R[v]]
            F.append(T)
            F.extend([[-a, -b] for a, b in combinations(T, 2)])
        F.extend(CardEnc.equals(list(S.values()), 2, vpool=pool).clauses)
        F.extend([[-g, L[x]], [-g, R[y]]])
        for (u, v), a in E.items():
            if (u, v) != (x, y):
                F.append([-g, -L[u], -R[v], -a])
        for side in (L, R):
            internal = []
            for b, a in back:
                z = fresh()
                internal.append(z)
                F.extend([[-z, side[b]], [-z, side[a]]])
            F.append([-g, *internal])

    def reach(start, live, arcs):
        seen = {start}
        while True:
            new = {v for u, v in arcs if u in seen and v in live} - seen
            if not new:
                return seen
            seen.update(new)

    cuts = 0
    with Glucose3(bootstrap_with=F) as solver:
        while solver.solve():
            model = set(solver.get_model())
            A = {e for e in edges if E[e] in model}
            failed = False
            reach_sizes = Counter()
            for s in range(3):
                for T in combinations(V, s):
                    live = set(V) - set(T)
                    for u in sorted(live):
                        reached = reach(u, live, A)
                        reach_sizes[s, len(reached)] += 1
                        if reached != live:
                            rest = live - reached
                            solver.add_clause([a for (v, w), a in E.items()
                                               if v in reached and w in rest])
                            cuts += 1
                            failed = True
                            break
                    if failed:
                        break
                if failed:
                    break
            if failed:
                continue
            print("CANDIDATE", n, width, "forward", sorted(A - set(back)))
            print("reach counts (deletion size, number reached)", sorted(reach_sizes.items()))
            for x, y in sorted(A):
                H = A - {(x, y)}
                T, L = next((T, L) for T in combinations(set(V) - {x, y}, 2)
                            if y not in (L := reach(x, set(V) - set(T), H)))
                print("arc, S, L:", (x, y), T, sorted(L))
            return
    print((n, width), "UNSAT;", len(forward), "forward bits;",
          len(core), "disjoint ordered return pairs, all blocked;",
          cuts, "lazy connectivity cuts", flush=True)

for i, (n, w) in enumerate(((18, 5), (20, 5), (18, 6), (20, 6))):
    experiment(n, w, show_core=(i == 0))
```
