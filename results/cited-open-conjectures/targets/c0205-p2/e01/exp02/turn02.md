```python
from itertools import combinations
from collections import Counter
import multiprocessing as mp
import time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def run(heads):
    tails = (0, 4, 5)
    ports = tuple(zip(tails, heads))
    V = range(24)
    full = (1 << 24) - 1
    pool = IDPool()
    local = {(u, v): pool.id(("arc", u, v))
             for u in range(8) for v in range(8) if u != v}
    cnf = []

    def degree(lits, d):
        cnf.extend([-i for i in c] for c in combinations(lits, d + 1))
        cnf.extend(list(c) for c in combinations(lits, len(lits) - d + 1))

    for u in range(8):
        degree([a for (v, w), a in local.items() if v == u],
               3 + (u >= 4) - (u in tails))
        degree([a for (v, w), a in local.items() if w == u],
               3 + (u < 4) - (u in heads))

    arcs = [(8*b + u, 8*b + v, a) for b in range(3)
            for (u, v), a in local.items()]
    fixed = [(8*b + u, 8*((b + 1) % 3) + v) for b in range(3) for u, v in ports]

    # Independent encoding: all 24 vertices receive explicit L/S/R labels.
    # No projected witness list, port-cost rule, or heavy-arc pruning is used.
    for u in range(4, 8):
        for v in range(4):
            e = local[u, v]
            L, S, R = [[pool.id((e, side, i)) for i in V] for side in "LSR"]
            for i in V:
                l, s, r = L[i], S[i], R[i]
                cnf.extend(([l, s, r], [-l, -s], [-l, -r], [-s, -r]))
            cnf.extend(CardEnc.atmost(S, bound=2, vpool=pool,
                                     encoding=EncType.seqcounter).clauses)
            cnf.extend(([-e, L[u]], [-e, R[v]]))
            cnf.extend([-L[i], -R[j]] for i, j in fixed)
            cnf.extend([-a, -L[i], -R[j]] for i, j, a in arcs if (i, j) != (u, v))

    deletions = [sum(1 << i for i in s) for n in range(3) for s in combinations(V, n)]
    assert len(deletions) == 301

    def crossing(l, r):
        if any((l >> i & 1) and (r >> j & 1) for i, j in fixed):
            return None
        return tuple(sorted({a for i, j, a in arcs if (l >> i & 1) and (r >> j & 1)}))

    # Seed with actual cuts of D-S having one side contained in block zero.
    seeds = set()
    for s in deletions:
        alive = full ^ s
        for side in range(1, 256):
            if side & s:
                continue
            other = alive ^ side
            for l, r in ((side, other), (other, side)):
                c = crossing(l, r)
                if c is not None:
                    seeds.add(c)
    cnf.extend(sorted(seeds))
    print(ports, "full-partition CNF:", pool.top, "variables,", len(cnf),
          "clauses including", len(seeds), "distinct seed connectivity clauses", flush=True)

    def reach(rows, root, alive):
        seen = todo = 1 << root
        while todo:
            bit = todo & -todo
            new = rows[bit.bit_length() - 1] & alive & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen

    tested = learned = 0
    with Solver(name="g4", bootstrap_with=cnf) as sat:
        while sat.solve():
            tested += 1
            model = set(sat.get_model())
            edges = fixed + [(i, j) for i, j, a in arcs if a in model]
            out, inc = [0]*24, [0]*24
            for i, j in edges:
                out[i] |= 1 << j
                inc[j] |= 1 << i
            assert len(set(edges)) == 84
            assert Counter((a.bit_count(), b.bit_count()) for a, b in zip(out, inc)) == {
                (3, 4): 12, (4, 3): 12}
            cuts = set()
            for s in deletions:
                alive = full ^ s
                root = (alive & -alive).bit_length() - 1
                for rows, reverse in ((out, False), (inc, True)):
                    side = reach(rows, root, alive)
                    if side != alive:
                        other = alive ^ side
                        c = crossing(other, side) if reverse else crossing(side, other)
                        assert c is not None and not any(a in model for a in c)
                        cuts.add(c)
            if cuts:
                for c in sorted(cuts):
                    sat.add_clause(c)
                learned += len(cuts)
                continue

            cert = []
            for u, v in edges:
                out[u] ^= 1 << v
                for s in deletions:
                    if s & ((1 << u) | (1 << v)):
                        continue
                    l = reach(out, u, full ^ s)
                    if not l >> v & 1:
                        r = full ^ (s | l)
                        assert [(i, j) for i, j in edges if l >> i & 1 and r >> j & 1] == [(u, v)]
                        if u < 8:
                            cert.append((u, v, s, l))
                        break
                else:
                    raise AssertionError(("noncritical", u, v))
                out[u] |= 1 << v
            print(ports, "VERIFIED SAT; block-zero internal arcs",
                  [p for p, a in local.items() if a in model],
                  "301 strong deletion checks; 84 critical arcs;",
                  "rotation certificates (tail,head,S bitmask,L bitmask)", cert, flush=True)
            return
        print(ports, "full-partition UNSAT;", tested, "models,", learned,
              "lazy cuts,", sat.accum_stats()["conflicts"], "conflicts", flush=True)

if __name__ == "__main__":
    ctx = mp.get_context("fork")
    cases = [(1, 2, 6), (6, 1, 2)]
    jobs = [ctx.Process(target=run, args=(h,)) for h in cases]
    end = time.monotonic() + 296
    for p in jobs:
        p.start()
    for h, p in zip(cases, jobs):
        p.join(max(0, end - time.monotonic()))
        if p.is_alive():
            p.terminate()
            p.join()
            print(h, "full-partition cross-check TIMEOUT", flush=True)
        elif p.exitcode:
            print(h, "full-partition cross-check ERROR", p.exitcode, flush=True)
```
