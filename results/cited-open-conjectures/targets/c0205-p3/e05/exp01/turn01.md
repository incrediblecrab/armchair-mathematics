```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def deletion_sets(n):
    return [(s, sum(1 << v for v in s))
            for k in range(3) for s in combinations(range(n), k)]

def transpose(a):
    t = [0] * len(a)
    for x, row in enumerate(a):
        for y in bits(row):
            t[y] |= 1 << x
    return t

def reach(a, x, keep):
    seen = front = 1 << x
    while front:
        nxt = 0
        for v in bits(front):
            nxt |= a[v]
        front = nxt & keep & ~seen
        seen |= front
    return seen

def failed_cuts(a, ds, limit):
    t = transpose(a)
    full = (1 << len(a)) - 1
    cuts = []
    for _, deleted in ds:
        keep = full ^ deleted
        x = (keep & -keep).bit_length() - 1
        for rev, rows in enumerate((a, t)):
            side = reach(rows, x, keep)
            if side != keep:
                other = keep ^ side
                cuts.append((other, side) if rev else (side, other))
                if len(cuts) == limit:
                    return cuts
    return cuts

def blocker(a, x, y, ds, avoid_root):
    keep0 = (1 << len(a)) - 1
    forbidden = (1 << x) | (1 << y) | int(avoid_root)
    b = a.copy()
    b[x] ^= 1 << y
    for s, d in ds:
        if not (d & forbidden) and not (reach(b, x, keep0 ^ d) & (1 << y)):
            return s
    return None

def assess(a, ds):
    t = transpose(a)
    heavy = [(x, y) for x in range(1, len(a)) if a[x].bit_count() > 3
             for y in bits(a[x] & ~1) if t[y].bit_count() > 3]
    bad = [e for e in heavy if blocker(a, *e, ds, True) is None]
    return len(heavy), bad

def trim(a, bad, ds):
    a = a.copy()
    t = transpose(a)
    for x, y in bad:
        if (a[x].bit_count() <= 3 or t[y].bit_count() <= 3
            or (a[x].bit_count(), t[x].bit_count()) == (4, 3)
            or (a[y].bit_count(), t[y].bit_count()) == (3, 4)):
            continue
        a[x] ^= 1 << y
        if failed_cuts(a, ds, 1):
            a[x] ^= 1 << y
        else:
            t[y] ^= 1 << x
    return a

def certificate(a):
    b = len(a) - 1
    g = [0] * (2 * b)
    for x, row in enumerate(a):
        for y in bits(row):
            if x == 0:
                g[b+y-1] |= 1 << (y-1)
            elif y == 0:
                g[x-1] |= 1 << (b+x-1)
            else:
                g[x-1] |= 1 << (y-1)
                g[b+y-1] |= 1 << (b+x-1)
    t = transpose(g)
    ds = deletion_sets(len(g))
    deg = [(i.bit_count(), o.bit_count()) for i, o in zip(t, g)]
    assert all(min(p) >= 3 and p != (3, 3) for p in deg)
    assert all(not ((row >> x) & 1) for x, row in enumerate(g))
    assert not failed_cuts(g, ds, 1)
    witnesses = []
    for x, row in enumerate(g):
        for y in bits(row):
            s = blocker(g, x, y, ds, False)
            assert s is not None
            witnesses.append(((x, y), s))
    print("HIT; H row masks, root 0:", a)
    print("Splice adjacency, indexed from 0:", [list(bits(row)) for row in g])
    print("(indegree,outdegree):", deg)
    print("Intact checks in size-then-lexicographic deletion-set order:",
          "1" * len(ds), "(1 = strong)")
    print("((deleted arc = failed ordered pair), blocker):", witnesses, flush=True)

def search(b, overlap):
    n = b + 1
    V = range(n)
    P = {1, 2, 3}
    Q = set(range(1, 1 + overlap)) | set(range(4, 7 - overlap))
    ds = deletion_sets(n)
    pool = IDPool()
    new = pool.id
    A = {(i, j): new() for i in V for j in V if i != j}
    ho = {i: new() for i in range(1, n)}
    hi = {i: new() for i in range(1, n)}
    solver = Minisat22()
    add = solver.add_clause

    def card(lits, bound, lower=False, guard=()):
        enc = CardEnc.atleast if lower else CardEnc.atmost
        for c in enc(lits=lits, bound=bound, vpool=pool).clauses:
            add(list(guard) + c)

    for i in range(1, n):
        add([A[i, 0] if i in P else -A[i, 0]])
        add([A[0, i] if i in Q else -A[0, i]])
        for h, row in ((ho[i], [A[i, j] for j in V if i != j]),
                       (hi[i], [A[j, i] for j in V if i != j])):
            card(row + [-h], 4, lower=True)
            card(row, 3, guard=[h])
        add([ho[i], hi[i]])
    # Any hit H is itself minimal, so Mader gives three more tight vertices
    # of each kind besides the root.
    for h in (ho, hi):
        card([-v for v in h.values()], 3, lower=True)
    for x in P:
        for y in Q - {x}:
            add([-A[x, y], -ho[x], -hi[y]])  # x -> 0 -> y is unblockable

    # Lex leaders for transpositions preserving both root neighborhoods.
    for i in range(1, n - 1):
        j = i + 1
        if (i in P, i in Q) != (j in P, j in Q):
            continue
        perm = list(V)
        perm[i], perm[j] = j, i
        pairs = [(ho[i], ho[j]), (hi[i], hi[j])]
        pairs.extend((v, A[perm[x], perm[y]]) for (x, y), v in A.items())
        used = set()
        prefix = []
        for u, v in pairs:
            key = min(u, v), max(u, v)
            if u == v or key in used:
                continue
            used.add(key)
            add(prefix + [u, -v])
            z = new()
            add(prefix + [u, v, z])
            add(prefix + [-u, -v, z])
            prefix = [-z]

    installed = set()
    def install(x, y):
        installed.add((x, y))
        L, R = [new() for _ in V], [new() for _ in V]
        sep = []
        for i in V:
            add([-L[i], -R[i]])
            if i in (0, x, y):
                add([L[i], R[i]])
            else:
                s = new()
                sep.append(s)
                add([L[i], R[i], s])
        card(sep, 2)
        add([R[y]])
        guard = [-A[x, y], -ho[x], -hi[y]]
        add(guard + [L[x]])
        add(guard + [L[i] for i in V if i not in (x, y)])
        add(guard + [R[i] for i in V if i not in (x, y)])
        for (u, v), arc in A.items():
            if (u, v) != (x, y):
                add([-L[u], -arc, -R[v]])

    best = None
    seen = strong = cutcount = 0
    status = "budget"
    deadline = monotonic() + 10.0
    timer = Timer(10.0, solver.interrupt)
    timer.start()
    try:
        while monotonic() < deadline:
            budget = 60000 - solver.accum_stats()["conflicts"]
            if budget <= 0:
                break
            solver.conf_budget(budget)
            ans = solver.solve_limited(expect_interrupt=True)
            if ans is None:
                break
            if not ans:
                status = "UNSAT"
                break
            seen += 1
            model = set(solver.get_model())
            a = [sum(1 << j for j in V if i != j and A[i, j] in model) for i in V]
            cuts = failed_cuts(a, ds, 12)
            if cuts:
                for left, right in set(cuts):
                    add([A[u, v] for u in bits(left) for v in bits(right)])
                    cutcount += 1
                continue
            strong += 1
            h, bad = assess(a, ds)
            options = [(a, h, bad)]
            if best is None or len(bad) <= best[0] + 2:
                at = trim(a, bad, ds)
                if at != a:
                    options.append((at, *assess(at, ds)))
            for rows, nh, misses in options:
                record = (len(misses), -nh, rows, misses)
                if best is None or record < best:
                    best = record
                if not misses:
                    certificate(rows)
                    return True
            assert not (set(bad) & installed)
            for x, y in bad[:2]:
                install(x, y)
    finally:
        timer.cancel()
        timer.join()
        solver.delete()
    print("nonroot,overlap", (b, overlap), status,
          "models,strong_models,connectivity_clauses,heavy_cut_gadgets",
          (seen, strong, cutcount, len(installed)),
          "best (unblocked, heavy, H row masks, unblocked arcs)",
          None if best is None else (best[0], -best[1], best[2], best[3]),
          flush=True)
    return False

for b in range(11, 16):
    for overlap in range(4):
        if search(b, overlap):
            raise SystemExit
```
