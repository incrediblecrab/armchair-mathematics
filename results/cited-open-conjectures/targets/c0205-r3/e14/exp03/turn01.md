```python
import itertools
import multiprocessing as mp
import time
from collections import Counter

import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def reach(rows, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & alive & ~seen
        todo |= new
        seen |= new
    return seen


def experiment(extra, shape):
    start = time.monotonic()
    tag = (extra, shape)
    n = 16 + extra
    V = range(n)
    full = (1 << n) - 1
    mid = {3, 5, 9} if shape == "star" else {3, 6, 12}
    A = {v for v in range(16) if v.bit_count() >= 3 or v in mid}
    A.update(range(16, 16 + extra // 2))  # A: outdegree exactly three
    B = set(V) - A                         # B: indegree exactly three
    fixed = {(u, u | (1 << i)) for u in range(16) for i in range(4)
             if not (u >> i) & 1}
    edges = sorted(fixed | {(u, v) for u in V for v in V
                            if u != v and max(u, v) >= 16})
    heavy = [(u, v) for u, v in edges if u in B and v in A]
    core_h = sorted(fixed.intersection(heavy))
    assert len(fixed) == 32 and len(core_h) == 12
    pool = IDPool()
    var = {e: pool.id() for e in edges}
    sat = Minisat22()
    add = sat.add_clause

    def card(xs, k, relation):
        if relation == "atleast" and k <= 0 or relation == "atmost" and k >= len(xs):
            return
        if k < 0 or k > len(xs):
            add([])
            return
        enc = getattr(CardEnc, relation)(lits=xs, bound=k, vpool=pool)
        sat.append_formula(enc.clauses)

    for e in fixed:
        add([var[e]])
    for v in V:
        for i, low in [(0, v in A), (1, v in B)]:
            es = [e for e in edges if e[i] == v]
            count = sum(e in fixed for e in es)
            card([var[e] for e in es if e not in fixed],
                 (3 if low else 4) - count, "equals" if low else "atleast")

    # Necessary forest restrictions, not a restriction on where separators lie.
    tree = nx.Graph()
    tree.add_nodes_from(range(16))
    tree.add_edges_from(core_h)
    assert nx.is_forest(tree)
    for comp in nx.connected_components(tree):
        for z in range(16, n):
            es = [var[e] for e in heavy if z in e and any(v in comp for v in e)]
            card(es, 1, "atmost")
    card([var[e] for e in heavy if e not in fixed], n - 1 - len(core_h), "atmost")

    # Relabel extras of each type in decreasing lexicographic order of
    # their core incidence vectors; ties need not be broken.
    for group in [sorted(A - set(range(16))), sorted(B - set(range(16)))]:
        for a, b in zip(group, group[1:]):
            equal = None
            for i in range(32):
                x, y = ((var[a, i], var[b, i]) if i < 16
                        else (var[i - 16, a], var[i - 16, b]))
                guard = [] if equal is None else [-equal]
                add(guard + [x, -y])
                nxt = pool.id()
                add(guard + [x, y, nxt])
                add(guard + [-x, -y, nxt])
                equal = nxt

    # Every strong candidate has a three-path routing from top to bottom.
    flow = {e: pool.id() for e in edges if e[1] != 15 and e[0] != 0}
    for e, f in flow.items():
        add([-f, var[e]])
    for v in V:
        ins = [f for (x, y), f in flow.items() if y == v]
        outs = [f for (x, y), f in flow.items() if x == v]
        if v == 15:
            card(outs, 3, "equals")
        elif v == 0:
            card(ins, 3, "equals")
        else:
            card(ins, 1, "atmost")
            card(outs, 1, "atmost")
            for f in ins:
                add([-f] + outs)
            for f in outs:
                add([-f] + ins)

    cuts = {}
    def encode_witness(e):
        if e in cuts:
            return
        x, y = e
        L, S, R = [[pool.id() for _ in V] for _ in range(3)]
        for v in V:
            add([-var[e], L[v], S[v], R[v]])
            add([-L[v], -S[v]])
            add([-R[v], -S[v]])
            add([-L[v], -R[v]])
        card(S, 2, "atmost")
        add([-var[e], L[x]])
        add([-var[e], R[y]])
        for (u, v), f in var.items():
            if (u, v) != e:
                add([-L[u], -R[v]] + ([] if (u, v) in fixed else [-f]))
        for (u, v), (L0, R0) in cuts.items():
            if y == v:
                for j in V:
                    add([-L[j], -L0[j]])
            if x == u:
                for j in V:
                    add([-R[j], -R0[j]])
        cuts[e] = L, R
        add([-L[15], -R[0]] + ([flow[e]] if e in flow else []))

    def anchor_bounds():
        # A core-only segment uses at most one fixed heavy cover.
        # Each path from rank >=3 to rank <=1 needs an extra, and its
        # first and last core segments contain no heavy cover. Across
        # three disjoint paths, at most extra-3 fixed heavy covers occur.
        for s in [7, 11, 13, 14, 15]:
            for t in [0, 1, 2, 4, 8]:
                flags = []
                for e in core_h:
                    L, R = cuts[e]
                    f = pool.id()
                    add([-L[s], -R[t], f])
                    flags.append(f)
                card(flags, extra - 3, "atmost")

    dels = [sum(1 << v for v in S) for k in range(3)
            for S in itertools.combinations(V, k)]
    assert len(dels) == 1 + n + n * (n - 1) // 2

    def export_zero(rows):
        es = {(u, v) for u in V for v in bits(rows[u])}
        assert fixed <= es and all(e in var for e in es)
        for v in V:
            d, i = rows[v].bit_count(), sum((r >> v) & 1 for r in rows)
            assert (d == 3 and i >= 4) if v in A else (i == 3 and d >= 4)
        for S in dels:
            live = full ^ S
            assert all(reach(rows, u, live) == live for u in bits(live))
        cert = []
        for u, v in sorted(es):
            reduced = rows.copy()
            reduced[u] ^= 1 << v
            for S in dels:
                if S & ((1 << u) | (1 << v)):
                    continue
                L = reach(reduced, u, full ^ S)
                if (L >> v) & 1:
                    continue
                R = full ^ (L | S)
                assert [(a, b) for a in bits(L) for b in bits(rows[a] & R)] == [(u, v)]
                cert.append((u, v, L, S, R))
                break
            else:
                raise AssertionError(("removable", u, v))
        print("ZERO", tag, "outmasks", rows, "partitions (u,v,L,S,R)", cert, flush=True)

    stats = Counter()
    best = None
    best_rows = None
    stage = 0
    frequent = Counter()
    learned = set()
    status = "TIMEOUT"
    while time.monotonic() - start < 292:
        elapsed = time.monotonic() - start
        # Start with cheap exact scoring, then impose simultaneous witnesses.
        if stage == 0 and (stats["strong"] >= 20 or elapsed >= 28):
            for e in core_h:
                encode_witness(e)
            anchor_bounds()
            stage = 1
        if stage == 1 and elapsed >= 135:
            for e in heavy:
                encode_witness(e)
            stage = 2
        sat.conf_budget(400)
        ans = sat.solve_limited()
        if ans is None:
            continue
        if not ans:
            status = "UNSAT"
            break
        stats["models"] += 1
        pos = set(i for i in sat.get_model() if i > 0)
        E = [e for e in edges if var[e] in pos]
        H = [e for e in heavy if var[e] in pos]
        rows = [0] * n
        cols = [0] * n
        for u, v in E:
            rows[u] |= 1 << v
            cols[v] |= 1 << u
        T = nx.Graph()
        T.add_edges_from(H)
        for cyc in nx.cycle_basis(T):
            bad = [((a, b) if a in B else (b, a))
                   for a, b in zip(cyc, cyc[1:] + cyc[:1])]
            add([-var[e] for e in bad if e not in fixed])
            stats["cycle_clauses"] += 1

        failures = set()
        for S in dels:
            live = full ^ S
            root = (live & -live).bit_length() - 1
            L = reach(rows, root, live)
            if L != live:
                failures.add((L, live ^ L))
            R = reach(cols, root, live)
            if R != live:
                failures.add((live ^ R, R))
        if failures:
            for L, R in failures:
                clause = tuple(var[u, v] for u in bits(L) for v in bits(R)
                               if (u, v) in var)
                if clause not in learned:
                    learned.add(clause)
                    add(list(clause))
                    stats["crossing_clauses"] += 1
            continue

        stats["strong"] += 1
        G = nx.DiGraph()
        G.add_nodes_from(V)
        G.add_edges_from(E)
        removable = []
        for e in H:
            u, v = e
            G.remove_edge(u, v)
            paths = list(nx.node_disjoint_paths(G, u, v, cutoff=3))
            G.add_edge(u, v)
            if len(paths) < 3:
                assert len(paths) == 2
                continue
            interiors = [w for p in paths for w in p[1:-1]]
            assert len(interiors) == len(set(interiors))
            used = {e} | {(a, b) for p in paths for a, b in zip(p, p[1:])}
            assert all(f in G.edges for f in used)
            add([-var[f] for f in sorted(used - fixed)])
            stats["bypass_clauses"] += 1
            removable.append(e)
            frequent[e] += 1
        score = (len(removable), len(H))
        if best is None or score < best:
            best, best_rows = score, rows
            print("BEST", tag, "removable/heavy", score, "m", len(E),
                  "strong_models", stats["strong"], flush=True)
        if not removable:
            export_zero(rows)
            status = "COUNTEREXAMPLE"
            break
        if stage == 1:
            for e in removable:
                if frequent[e] >= 3:
                    encode_witness(e)

    print("END", tag, status, "best(removable,total_heavy)", best,
          "outmasks", best_rows, "checks_per_strong_graph", len(dels),
          "direct_witnesses", len(cuts), "counts", dict(stats),
          "seconds", round(time.monotonic() - start, 1), flush=True)
    sat.delete()


if __name__ == "__main__":
    ctx = mp.get_context("fork")
    jobs = [ctx.Process(target=experiment, args=(size, shape))
            for size in (6, 8) for shape in ("star", "path")]
    for job in jobs:
        job.start()
    for job in jobs:
        job.join()
    assert all(job.exitcode == 0 for job in jobs)
```
