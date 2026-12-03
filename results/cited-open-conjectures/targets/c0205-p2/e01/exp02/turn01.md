```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import multiprocessing as mp
import time
from pysat.solvers import Solver

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def reach(adj, root, alive):
    seen = todo = 1 << root
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length() - 1] & alive & ~seen
        seen |= new
        todo |= new
    return seen

def search(heads):
    tails = (0, 4, 5)
    tag = f"ports={tuple(zip(tails, heads))}"
    vertices = range(8)
    pairs = [(u, v) for u in vertices for v in vertices if u != v]
    var = {e: i for i, e in enumerate(pairs, 1)}
    outdeg = [3 + (u >= 4) - (u in tails) for u in vertices]
    indeg = [3 + (v < 4) - (v in heads) for v in vertices]
    dims = [([var[u, v] for v in vertices if v != u], outdeg[u]) for u in vertices]
    dims += [([var[u, v] for u in vertices if u != v], indeg[v]) for v in vertices]
    cnf = []
    for row, d in dims:
        cnf.extend([-i for i in c] for c in combinations(row, d + 1))
        cnf.extend(list(c) for c in combinations(row, len(row) - d + 1))
    capacities = [(sum(1 << i for i in row), d) for row, d in dims]

    # Project a full (L,S,R) witness onto the block containing its sole arc.
    # A mixed relay block with no internal L->R arc is impossible if its
    # local S plus all external heads of L-exits (or tails of R-entries)
    # costs <= 2: those deletions would disconnect the original graph.
    relays, focal = set(), []
    for p in product(range(3), repeat=8):  # 0=L, 1=S, 2=R
        s = p.count(1)
        if s > 2:
            continue
        a = sum(1 << i for i, u in enumerate(tails) if p[u] == 0)
        b = sum(1 << i for i, v in enumerate(heads) if p[v] == 2)
        mixed = 0 in p and 2 in p
        if not mixed or s + min(a.bit_count(), b.bit_count()) > 2:
            relays.add((s, a, b))
        if mixed:
            crossing = sum(1 << var[u, v] for u, v in pairs
                           if p[u] == 0 and p[v] == 2)
            focal.append((s, a, b, crossing))

    @lru_cache(None)
    def projects(s, a, b):
        return any(s + t + w <= 2 and not (a & f or c & g or h & b)
                   for t, c, f in relays for w, h, g in relays)

    cuts = set()
    for s, a, b, crossing in focal:
        possible = projects(s, a, b)
        # Check necessity by the relay enumeration above. Sufficiency is
        # constructive: delete local S and kill the cheaper set of ports.
        assert possible == (s + min(a.bit_count(), b.bit_count()) <= 2)
        if possible:
            cuts.add(crossing)
    minimal = []
    for c in sorted(cuts, key=lambda x: (x.bit_count(), x)):
        if not any(d & c == d for d in minimal):
            minimal.append(c)
            cnf.append(list(bits(c)))

    # Every mandatory cut must contain an arc, so if a cut has sole arc e,
    # any inclusion-minimal mandatory cut inside it also has sole arc e.
    top = len(pairs)
    options = []
    for u in range(4, 8):
        for v in range(4):
            e = var[u, v]
            witnesses = []
            for c in minimal:
                if not c & (1 << e):
                    continue
                forbidden = c ^ (1 << e)
                if any((row & ~forbidden).bit_count() < d for row, d in capacities):
                    continue
                top += 1
                witnesses.append(top)
                cnf.extend([-top, -j] for j in bits(forbidden))
            cnf.append([-e, *witnesses])
            options.append(len(witnesses))

    print(tag, "distinct projected cuts", len(cuts), "minimal cuts", len(minimal),
          "witness options per internal y->x", options, flush=True)
    full = (1 << 24) - 1
    deletions = [sum(1 << i for i in c) for k in range(3)
                 for c in combinations(range(24), k)]
    fixed = [(8*i + u, 8*((i+1) % 3) + v) for i in range(3)
             for u, v in zip(tails, heads)]
    tried = lazy = 0
    with Solver(name="g4", bootstrap_with=cnf) as sat:
        while sat.solve():
            tried += 1
            model = set(sat.get_model())
            internal = [e for e in pairs if var[e] in model]
            edges = fixed + [(8*i + u, 8*i + v) for i in range(3) for u, v in internal]
            adj, rev = [0]*24, [0]*24
            for u, v in edges:
                adj[u] |= 1 << v
                rev[v] |= 1 << u
            degrees = Counter((a.bit_count(), b.bit_count()) for a, b in zip(adj, rev))
            assert degrees == {(3, 4): 12, (4, 3): 12} and len(set(edges)) == 84

            added = set()
            for S in deletions:
                alive = full ^ S
                root = (alive & -alive).bit_length() - 1
                L = reach(adj, root, alive)
                if L == alive:
                    R = reach(rev, root, alive)
                    if R == alive:
                        continue
                    L = alive ^ R
                R = alive ^ L
                assert not any((L >> u & 1) and (R >> v & 1) for u, v in fixed)
                clause = tuple(sorted({var[u % 8, v % 8] for u in bits(L) for v in bits(R)
                                       if u // 8 == v // 8}))
                assert not any(i in model for i in clause)
                added.add(clause)
            if added:
                for clause in sorted(added):
                    sat.add_clause(list(clause))
                lazy += len(added)
                continue

            cert = []
            for u, v in edges:
                adj[u] ^= 1 << v
                for S in deletions:
                    if S & ((1 << u) | (1 << v)):
                        continue
                    L = reach(adj, u, full ^ S)
                    if not L & (1 << v):
                        R = full ^ (L | S)
                        assert [(i, j) for i, j in edges if L >> i & 1 and R >> j & 1] == [(u, v)]
                        if u < 8:
                            cert.append((u, v, list(bits(S)), list(bits(L))))
                        break
                else:
                    raise AssertionError(("noncritical arc", u, v, internal))
                adj[u] ^= 1 << v
            print(tag, "VERIFIED SAT; internal arcs", internal, "degrees", dict(degrees),
                  "strong deletion checks", len(deletions), "critical arcs verified", len(edges),
                  "orbit certificates (tail,head,S,L)", cert, flush=True)
            return
        print(tag, "UNSAT", "candidate matrices", tried, "lazy clauses", lazy,
              "solver conflicts", sat.accum_stats()["conflicts"], flush=True)

if __name__ == "__main__":
    ctx = mp.get_context("fork")
    cases = [(1, 2, 6), (6, 1, 2)]
    jobs = [ctx.Process(target=search, args=(h,)) for h in cases]
    deadline = time.monotonic() + 296
    for job in jobs:
        job.start()
    for h, job in zip(cases, jobs):
        job.join(max(0, deadline - time.monotonic()))
        if job.is_alive():
            job.terminate()
            job.join()
            print("heads", h, "TIMEOUT; inconclusive", flush=True)
        elif job.exitcode != 0:
            print("heads", h, "ERROR", job.exitcode, flush=True)
```
