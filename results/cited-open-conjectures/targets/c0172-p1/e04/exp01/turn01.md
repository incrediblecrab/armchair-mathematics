```python
from itertools import combinations, product, count
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22, Glucose4
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m -= t

def mask(xs):
    return sum(1 << x for x in set(xs))

def incidence(F):
    d = defaultdict(list)
    for i, t in enumerate(F):
        for a, b in zip(t, t[1:] + t[:1]):
            d[tuple(sorted((a, b)))].append(i)
    return d

def disk(n, seed):
    rng = Random(seed)
    b = rng.randint(n // 2 + 1, n - 4)
    boundary = list(range(b))
    q, F = boundary[:], []
    while len(q) > 3:
        i = rng.randrange(len(q))
        F.append((q[i-1], q[i], q[(i+1) % len(q)]))
        q.pop(i)
    F.append(tuple(q))
    for w in range(b, n):
        if rng.randrange(5) < 3:
            d = incidence(F)
            edge = rng.choice(sorted(e for e in d if len(d[e]) == 2))
            ids = d[edge]
            new = []
            for j in ids:
                t = F[j]
                i = next(i for i in range(3)
                         if {t[i], t[(i+1) % 3]} == set(edge))
                a, z, c = t[i:] + t[:i]
                new.extend(((a, w, c), (w, z, c)))
            F = [t for j, t in enumerate(F) if j not in ids] + new
        else:
            a, z, c = F.pop(rng.randrange(len(F)))
            F.extend(((a, z, w), (z, c, w), (c, a, w)))
    G = nx.Graph()
    G.add_edges_from(incidence(F))
    if nx.is_chordal(G):
        return
    autos = nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()
    next(autos)
    if next(autos, None) is not None:
        return
    return boundary, F

def unpack_holes(F):
    holes = []
    for (a, b), ids in sorted(incidence(F).items()):
        if len(ids) != 2:
            continue
        i, j = ids
        t = F[i]
        if t[(t.index(a)+1) % 3] != b:
            i, j = j, i
        y, = set(F[i]) - {a, b}
        x, = set(F[j]) - {a, b}
        holes.append(((a, x, b, y), frozenset((i, j))))
    return holes

def oriented(r, k):
    return r[1:] + r[:1] if k // 2 else r

def accepts(c, r, k):
    a, x, b, y = (c[v] for v in oriented(r, k))
    return (not ({a, b} & {x, y})
            and (a == b or (x == y) == (k % 2 == 0)))

# Check the parity test against actual path-triangle constraints.
for w in product(range(4), repeat=4):
    a, x, b, y = w
    for m in (2, 3):
        ok = False
        for mid in product(range(4), repeat=m-1):
            p = (x,) + mid + (y,)
            if all(len({s, u, v}) == 3 for s in (a, b) for u, v in zip(p, p[1:])):
                ok = True
                break
        assert ok == accepts(w, (0, 1, 2, 3), m-2)

def expanded(B, F, H, chosen, guards, coloring):
    n = 1 + max(map(max, F))
    fresh = count(n)
    c = None if coloring is None else list(coloring)
    T = []
    def vertex(col=None):
        v = next(fresh)
        if c is not None:
            assert len(c) == v
            c.append(col)
        return v
    def face(t, guarded):
        if not guarded:
            T.append(t)
            return
        a, b, d = t
        col = None
        if c is not None:
            missing = set(range(4)) - {c[a], c[b], c[d]}
            assert len(missing) == 1
            col = missing.pop()
        v = vertex(col)
        T.extend(((a, b, v), (b, d, v), (d, a, v)))
    removed = set().union(*(H[h][1] for h, k in chosen))
    for i, t in enumerate(F):
        if i not in removed:
            face(t, i in guards)
    for h, k in chosen:
        a, x, b, y = oriented(H[h][0], k)
        m = 2 + k % 2
        cols = [None] * (m-1)
        if c is not None:
            for cols in product(range(4), repeat=m-1):
                p = (c[x],) + cols + (c[y],)
                if all(len({c[s], u, v}) == 3
                       for s in (a, b) for u, v in zip(p, p[1:])):
                    break
            else:
                raise AssertionError("rim did not extend")
        p = [x] + [vertex(col) for col in cols] + [y]
        for u, v in zip(p, p[1:]):
            face((a, u, v), True)
            face((b, v, u), True)
    faces = T + [tuple(reversed(B))]
    rot = [dict() for _ in range(1 + max(map(max, T)))]
    for f in faces:
        assert len(set(f)) == len(f)
        for i, v in enumerate(f):
            a, b = f[i-1], f[(i+1) % len(f)]
            assert a not in rot[v]
            rot[v][a] = b
    cycles = []
    for v, d in enumerate(rot):
        assert v not in d and set(d) == set(d.values())
        a = min(d)
        cyc = [a]
        while d[cyc[-1]] != a:
            cyc.append(d[cyc[-1]])
        assert len(cyc) == len(d) and all(v in rot[u] for u in d)
        cycles.append(cyc)
    assert nx.is_connected(nx.Graph(dict(enumerate(cycles))))
    assert len(rot) - sum(map(len, rot)) // 2 + len(faces) == 2
    if c is not None:
        counts = [len({c[u] for u in d}) for d in rot]
        assert all(t >= min(3, len(d)) for t, d in zip(counts, rot))
        return ''.join(map(str, c)), dict(sorted(Counter(counts).items()))
    return cycles

def independent(rot):
    # No rim, guard, properness, or symmetry assumptions. Two bits per vertex.
    p, clauses, dif = IDPool(), [], {}
    X = [[p.id(), p.id()] for _ in rot]
    def different(a, b):
        e = tuple(sorted((a, b)))
        if e not in dif:
            d = dif[e] = p.id()
            for s in product((0, 1), repeat=2):
                clauses.append([-d] + [(-x if z else x)
                    for v in e for x, z in zip(X[v], s)])
        return dif[e]
    for ns in rot:
        witnesses = []
        for W in combinations(ns, min(3, len(ns))):
            t = p.id()
            witnesses.append(t)
            for a, b in combinations(W, 2):
                clauses.append([-t, different(a, b)])
        clauses.append(witnesses)
    with Glucose4(bootstrap_with=clauses, with_proof=True) as s:
        if s.solve():
            model = set(s.get_model())
            return "SAT", [sum((int(z in model) << i) for i, z in enumerate(row))
                           for row in X]
        import hashlib
        proof = '\n'.join(s.get_proof() or []).encode()
        return "UNSAT", (p.top, len(clauses), len(proof), hashlib.sha256(proof).hexdigest())

def run(n, seed, B, F, deadline):
    H = unpack_holes(F)
    d, f = len(H), len(F)
    allv = (1 << n) - 1
    N = [set() for _ in range(n)]
    for a, b in incidence(F):
        N[a].add(b)
        N[b].add(a)
    Nm = list(map(mask, N))
    fm = list(map(mask, F))
    rm = [mask(r) for r, _ in H]
    near = [mask(u for v in r for u in N[v]) for r, _ in H]

    @lru_cache(None)
    def big(U):
        out = []
        while U.bit_count() >= 8:
            front = U & -U
            U ^= front
            C = front
            while front:
                adj = 0
                for v in bits(front):
                    adj |= Nm[v]
                front = adj & U
                C |= front
                U ^= front
            if C.bit_count() >= 8:
                out.append(C)
        return tuple(out)
    def target(U, i, j):
        return any(C & near[i] and C & near[j] for C in big(U))

    with Minisat22() as M, Minisat22() as S:
        p = IDPool()
        h = [p.id() for _ in H]
        k = [[p.id() for _ in range(4)] for _ in H]
        g = [p.id() for _ in F]
        u = [p.id() for _ in N]
        for clause in CardEnc.equals(h, 2, vpool=p).clauses:
            M.add_clause(clause)
        for clause in CardEnc.atleast(u, 8, vpool=p).clauses:
            M.add_clause(clause)
        for i, (r, ids) in enumerate(H):
            M.add_clause([-h[i]] + k[i])
            for t in k[i]:
                M.add_clause([-t, h[i]])
            for a, b in combinations(k[i], 2):
                M.add_clause([-a, -b])
            for j in ids:
                M.add_clause([-h[i], -g[j]])
        pairs = []
        for i, j in combinations(range(d), 2):
            if H[i][1] & H[j][1] or not target(allv & ~(rm[i] | rm[j]), i, j):
                M.add_clause([-h[i], -h[j]])
            else:
                pairs.append((i, j))
        for v in range(n):
            covers = ([g[j] for j, t in enumerate(F) if v in t]
                      + [h[i] for i, (r, _) in enumerate(H) if v in r])
            M.add_clause([u[v]] + covers)
            for t in covers:
                M.add_clause([-u[v], -t])
        M.set_phases(g + [-t for t in u])

        p = IDPool()
        X = [[p.id() for _ in range(4)] for _ in N]
        for row in X:
            S.add_clause(row)
            for a, b in combinations(row, 2):
                S.add_clause([-a, -b])
        S.add_clause([X[0][0]])
        eqs = {}
        def eq(a, b):
            e = tuple(sorted((a, b)))
            if e not in eqs:
                q = eqs[e] = p.id()
                for x, y in zip(X[a], X[b]):
                    S.add_clause([-x, -y, q])
                    S.add_clause([-q, -x, y])
            return eqs[e]
        G, U, K = [], [], []
        for t in F:
            z = p.id()
            G.append(z)
            for a, b in combinations(t, 2):
                S.add_clause([-z, -eq(a, b)])
        for ns in N:
            z = p.id()
            U.append(z)
            for cols in combinations(range(4), min(3, len(ns)) - 1):
                S.add_clause([-z] + [X[v][c] for v in sorted(ns)
                                      for c in range(4) if c not in cols])
        for r, ids in H:
            row = []
            for t in range(4):
                z = p.id()
                row.append(z)
                a, x, b, y = oriented(r, t)
                for v in (a, b):
                    for w in (x, y):
                        S.add_clause([-z, -eq(v, w)])
                tips = eq(x, y)
                S.add_clause([-z, eq(a, b), -tips if t % 2 else tips])
            K.append(row)

        modes, skipped, checks, best = Counter(), 0, 0, None
        while M.solve():
            if monotonic() >= deadline:
                return None
            model = set(M.get_model())
            i, j = [a for a in range(d) if h[a] in model]
            uc = mask(v for v in range(n) if u[v] in model)
            if not target(uc, i, j):
                M.add_clause([-h[i], -h[j]] + [u[v] for v in bits(allv ^ uc)])
                skipped += 1
                continue
            chosen = [(a, next(t for t in range(4) if k[a][t] in model)) for a in (i, j)]
            guards = [l for l in range(f) if g[l] in model]
            rimass = [K[a][t] for a, t in chosen]
            avail = [l for l in range(f) if l not in H[i][1] | H[j][1]]
            required = [U[v] for v in bits(uc)]
            for mode, (gg, uu) in enumerate(((avail, U), (avail, required),
                                               (guards, U), (guards, required))):
                if S.solve(assumptions=rimass + [G[l] for l in gg] + uu):
                    break
            else:
                rot = expanded(B, F, H, chosen, guards, None)
                print("FRAME MISS", n, seed, "outer", B, "faces", F,
                      "oriented rims/lengths", [(oriented(H[a][0], t), 2+t%2)
                                                for a, t in chosen],
                      "guard indices", guards, "uncovered", list(bits(uc)), flush=True)
                print("expanded rotation", rot, "independent", independent(rot), flush=True)
                raise SystemExit
            modes[mode] += 1
            checks += 1
            sm = set(S.get_model())
            c = [next(z for z in range(4) if row[z] in sm) for row in X]
            block = ([g[l] for l, face in enumerate(F) if len({c[v] for v in face}) != 3]
                     + [u[v] for v, ns in enumerate(N)
                        if len({c[w] for w in ns}) < min(len(ns), 3)]
                     + [k[a][t] for a, (r, _) in enumerate(H) for t in range(4)
                        if not accepts(c, r, t)])
            assert not (model & set(block))
            M.add_clause(block)

            if checks == 1 or (mode >= 2 and checks % 7 == 0):
                # Exact joint type table on a saturated placement with the same U.
                satg = [l for l in avail if not fm[l] & uc]
                assert mask(v for l in satg for v in F[l]) | rm[i] | rm[j] == allv ^ uc
                base = [G[l] for l in satg]
                typ = []
                for a, t in chosen:
                    A, x, b, y = oriented(H[a][0], t)
                    base.extend(-eq(v, w) for v in (A, b) for w in (x, y))
                    q, z = eq(A, b), eq(x, y)
                    typ.append([(q, z), (q, -z), (-q, z), (-q, -z)])
                support, relaxed = [], []
                for a, b in product(range(4), repeat=2):
                    ass = base + list(typ[0][a] + typ[1][b])
                    name = "ABCD"[a] + "ABCD"[b]
                    if S.solve(assumptions=ass):
                        relaxed.append(name)
                        if S.solve(assumptions=ass + required):
                            support.append(name)
                rects = [sum(w[0] in s and w[1] in t for w in support)
                         for s, t in product(("ABC", "ABD"), repeat=2)]
                score = (min(rects), len(support), len(support)-len(relaxed))
                if best is None or score < best[0]:
                    best = (score, [(oriented(H[a][0], t), 2+t%2) for a, t in chosen],
                            satg, list(bits(uc)), relaxed, support, rects)
            if checks == 1:
                example = ([(oriented(H[a][0], t), 2+t%2) for a, t in chosen],
                           guards, expanded(B, F, H, chosen, guards, c))
    # Independently count the entire searched domain, including nonsaturated masks.
    patterns = placements = 0
    for i, j in pairs:
        dp = {rm[i] | rm[j]: 1}
        for l, t in enumerate(fm):
            if l in H[i][1] or l in H[j][1]:
                continue
            nxt = dp.copy()
            for cover, w in dp.items():
                z = cover | t
                if z.bit_count() <= n - 8:
                    nxt[z] = nxt.get(z, 0) + w
            dp = nxt
        for cover, w in dp.items():
            if target(allv ^ cover, i, j):
                patterns += 1
                placements += 16*w
    return len(pairs), patterns, placements, modes, skipped, best, (example if checks else None)

start = monotonic()
tot = Counter()
mode_tot = Counter()
best_global = None
for z in range(96):
    n = (18, 19, 20, 17)[z % 4]
    seed = 12030000 + z
    out = disk(n, seed)
    if out is None:
        continue
    B, F = out
    res = run(n, seed, B, F, start + 225)
    if res is None:
        break
    pairs, patterns, placements, modes, skipped, best, example = res
    tot.update(disks=1, eligible_diagonal_pairs=pairs, pair_uncovered_profiles=patterns,
               oriented_parity_guard_placements=placements, geometry_cuts=skipped)
    mode_tot.update(modes)
    print("CLOSED", seed, n, len(B), pairs, patterns, placements, dict(modes),
          "tightest sampled", None if best is None else best[0], flush=True)
    if best is not None and (best_global is None or best[0] < best_global[0]):
        best_global = (best[0], seed, n, B, F, best[1:])
    if tot["disks"] == 1:
        print("first verified expanded witness: rims/lengths, guard face indices,"
              " coloring and neighborhood histogram", example, "base faces", F, flush=True)
    if monotonic() - start > 218:
        break
print("TOTAL completed disks only", dict(tot), "master witnesses by strength", dict(mode_tot))
print("TIGHTEST: score, seed, order, boundary, oriented triangles,"
      " (rims/lengths, saturated guard indices, uncovered, relaxed support,"
      " actual joint support, EE/EO/OE/OO sizes)", best_global)
```
