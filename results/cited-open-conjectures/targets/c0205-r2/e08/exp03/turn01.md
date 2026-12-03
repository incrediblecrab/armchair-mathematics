```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

X = tuple(range(7))
Y = tuple(range(7, 14))
Z = (14, 15, 16)
V = tuple(range(17))
R, C = Y + Z, X + Z
E = [(u, v) for u in R for v in C if u != v]
ALL = (1 << 17) - 1
seps = [sum(1 << v for v in s) for k in range(3) for s in combinations(V, k)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def suffixes(order, s):
    m = 0
    yield m
    for v in reversed(order):
        if not (s >> v) & 1:
            m |= 1 << v
            yield m

def run(a):
    L = {(X[i], X[j]) for i in range(7) for j in range(i+1, min(i+4, 7))}
    L |= {(Y[j], Y[i]) for i in range(7) for j in range(i+1, min(i+4, 7))}
    for i, zs in [(4, Z[:1]), (5, Z[1:]), (6, Z)]:
        L.update((X[i], z) for z in zs)
    for i, zs in [(4, [Z[a-1]]), (5, [z for z in Z if z != Z[a-1]]), (6, Z)]:
        L.update((z, Y[i]) for z in zs)
    assert len(L) == 42 and not L.intersection(E)
    rd = {u: 4-sum(i == u for i,j in L) for u in R}
    cd = {v: 4-sum(j == v for i,j in L) for v in C}
    assert sum(rd.values()) == sum(cd.values()) == 19
    row = {u: sum(1 << i for i,(v,w) in enumerate(E) if u == v) for u in R}
    col = {u: sum(1 << i for i,(v,w) in enumerate(E) if u == w) for u in C}
    interface = [(1 << u, 1 << v) for u,v in L if u in Z or v in Z]
    zsubs = [m << 14 for m in range(8)]
    def incident(part, masks, cache):
        if part not in cache:
            cache[part] = sum(masks.get(v, 0) for v in bits(part))
        return cache[part]
    rc, cc, cuts = {}, {}, {}
    total = 0
    for s in seps:
        for xx in suffixes(X, s):
            for yy in suffixes(Y[::-1], s):
                for zz in zsubs:
                    if zz & s:
                        continue
                    A = xx | yy | zz
                    B = ALL ^ (s | A)
                    if not A or not B or any(A & u and B & v for u,v in interface):
                        continue
                    total += 1
                    m = incident(A, row, rc) & incident(B, col, cc)
                    cuts.setdefault(m, (A, s))
    minimal = []
    for m in sorted(cuts, key=lambda x: (x.bit_count(), x)):
        if not any(t & m == t for t in minimal):
            minimal.append(m)
    print("a, cuts, distinct, minimal:", a, total, len(cuts), len(minimal), flush=True)

    cnf = []
    groups = [(row[u], rd[u]) for u in R] + [(col[v], cd[v]) for v in C]
    for g,d in groups:
        vs = [i+1 for i in bits(g)]
        cnf.extend([-(i) for i in t] for t in combinations(vs, d+1))
        cnf.extend(list(t) for t in combinations(vs, len(vs)-d+1))
    cnf.extend([i+1 for i in bits(m)] for m in minimal)
    solver = Solver(name='g4', bootstrap_with=cnf)

    def decode():
        pos = set(v for v in solver.get_model() if 1 <= v <= len(E))
        H = sum(1 << (i-1) for i in pos)
        assert all((H & g).bit_count() == d for g,d in groups)
        assert all(H & m for m in minimal)
        priv = {i: cuts[m][1] for m in minimal if (t := H & m).bit_count() == 1
                for i in bits(t)}
        return H, priv

    if not solver.solve():
        print("No degree-feasible hitting set", flush=True)
        solver.delete()
        return
    best, private = decode()

    # Find all possible sole crossings, conditional on both degrees and all hits.
    options = []
    for m in minimal:
        if any(d - (g & ~m).bit_count() >= 2 for g,d in groups):
            continue
        vs = [i+1 for i in bits(m)]
        ok = [i for i in vs if solver.solve(assumptions=[-j for j in vs if j != i])]
        if ok:
            options.append((vs, ok))
    eligible = set(i for _, ok in options for i in ok)
    print("usable masks, eligible edges, eligible incidences, initial score:",
          len(options), len(eligible), sum(len(ok) for _,ok in options), len(private), flush=True)

    top = len(E)
    witnesses = {i: [] for i in range(1, top+1)}
    for vs, ok in options:
        top += 1
        w = top
        for i in set(vs).difference(ok):
            solver.add_clause([-w, -i])
        for i,j in combinations(ok, 2):
            solver.add_clause([-w, -i, -j])
        for i in ok:
            witnesses[i].append(w)
    rem = []
    for i,ws in witnesses.items():
        top += 1
        rem.append(top)
        solver.add_clause([-i, top] + ws)
        solver.add_clause([-top, i])
    tot = ITotalizer(lits=rem, ubound=19, top_id=top)
    solver.append_formula(tot.cnf.clauses)
    lo, hi = len(private), min(19, len(eligible))
    deadline = monotonic() + 95
    while lo < hi:
        target = (lo + hi + 1) // 2
        timer = Timer(max(0.01, deadline-monotonic()), solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(assumptions=[-tot.rhs[19-target]], expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        if ans is None:
            print("unresolved threshold", target, flush=True)
            break
        if not ans:
            hi = target - 1
        else:
            best, private = decode()
            lo = len(private)
            assert lo >= target
        print("score interval", lo, hi, flush=True)

    # Audit the optimum/lower-bound object independently, using reachability.
    H = [E[i] for i in bits(best)]
    D = sorted(L.union(H))
    def reach(adj, u, s):
        seen = front = 1 << u
        while front:
            nxt = 0
            for v in bits(front):
                nxt |= adj[v]
            front = nxt & ~(s | seen)
            seen |= front
        return seen
    def adjacency(arcs):
        out = [0]*17
        for u,v in arcs:
            out[u] |= 1 << v
        return out
    out = adjacency(D)
    rev = adjacency([(v,u) for u,v in D])
    for s in seps:
        live = ALL ^ s
        u = next(bits(live))
        assert reach(out,u,s) == reach(rev,u,s) == live
    cert = {}
    for u,v in D:
        out[u] ^= 1 << v
        for s in seps:
            if not s & ((1 << u) | (1 << v)) and not reach(out,u,s) & (1 << v):
                cert[u,v] = tuple(bits(s))
                break
        out[u] ^= 1 << v
    assert L <= cert.keys() and set(H) & cert.keys() == {E[i] for i in private}
    print("RESULT a, lower, upper:", a, lo, hi, "H:", H, flush=True)
    print("private heavy separators:", [(e,cert[e]) for e in H if e in cert], flush=True)
    if lo == 19:
        print("all separators:", sorted(cert.items()), flush=True)
    solver.delete()
    tot.delete()

for a in (1, 2):
    run(a)
```
